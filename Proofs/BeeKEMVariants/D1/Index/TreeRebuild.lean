module

public import Proofs.BeeKEMVariants.D1.Index.TreeFast
public import Proofs.BeeKEMVariants.D1.Tables.CatchUpRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree.Fast

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster CatchUp

variable {M : Nat} {g : Variants.C1.History (Fin M)} {s t : View}
  {idx : Range.Index} {f : Generation (Key M)} {next : Table M} {is : List Nat}
  {b : Batch M} {z : Buffer M}

theorem front_first (before : Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx) (b : Batch M) :
    (front f next b.cap).1 = (b.first idx (rows g s)).1 := by
  have order : (rows g s).Pairwise (fun x y ↦ stamp x ≤ stamp y) := by
    refine (HotRoster.sorted _ _).imp ?_
    intro x y lt
    exact (Prod.Lex.lt_iff.mp lt).elim (·.le) (·.1.le)
  rw [(front_spec before b.cap).1, collect_eq, before.tree.listed, scan_eq,
    Threshold.scan_exact order]
  apply List.Pairwise.eq_of_mem_iff ((HotRoster.sorted _ _).filter _)
    (cut_sorted _ _ _ (HotRoster.sorted _ _))
  intro k
  rw [List.mem_filter, decide_eq_true_eq]
  exact (Batch.first_mem (b := b) rep).symm

def livePart (f : Generation (Key M)) (next : Table M) (z : Buffer M) :=
  let part := front f next z.cap
  let kept := select (fun k ↦ !z.gone.hit (user k)) part.1
  (kept.1, part.2 + kept.2 + 1)

theorem livePart_spec (before : Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx) (ok : Models b z) :
    livePart f next z =
      (b.keep idx (rows g s), 2 * (b.first idx (rows g s)).1.length + 3) := by
  have eq := congrArg Prod.fst (ok.survivors idx (rows g s))
  change (select _ (cut _ _ _ _).1).1 = _ at eq
  simp only [livePart, (front_spec before b.cap).2, ok.cap, front_first before rep]
  rw [ok.cap] at eq
  change (select (fun k ↦ !z.gone.hit (user k)) (b.first idx (rows g s)).1).1 =
    b.keep idx (rows g s) at eq
  rw [eq, select_spec]
  exact congrArg (Prod.mk _) (by dsimp only; omega)

def blend (f : Generation (Key M)) (next : Table M) (old : Fin M → Option Nat)
    (z : Buffer M) (ls : Fin M → Nat) : CatchUp.Output M :=
  let live := livePart f next z
  let fresh := z.supplement old
  let merged := CatchUp.merge live.1 fresh.1
  let output := emit ls merged.1
  ⟨merged.1,output.1,live.2 + fresh.2 + merged.2 + output.2 + 1⟩

theorem blend_spec (before : Linked f next g s) (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (ok : Models (prepare idx (drops g s) (packets g is)) z) (bound : z.pending.length ≤ is.length) :
    let out := blend f next (binding g s) z (last g t)
    out.keys = rows g t ∧ out.slots = Stage.listAt g t ∧
      out.frames ≤ combining (Roster.roster g t).card is.length := by
  let b := prepare idx (drops g s) (packets g is)
  let old := b.keep idx (rows g s)
  let new := b.extra (binding g s)
  obtain ⟨first,_,_⟩ := chain.reads rep
  obtain ⟨part,extra⟩ := ok.supplement (binding g s) bound
  have merged : (CatchUp.merge old new).1 = rows g t :=
    (CatchUp.merge_spec old new).1.trans (chain.merge_eq rep)
  have total := (merge_perm old new).length_eq
  rw [merged,length_rows,List.length_append] at total
  have cost := (CatchUp.merge_spec old new).2
  rw [← total] at cost
  dsimp only [blend]
  rw [livePart_spec before rep ok,part]
  change (CatchUp.merge old new).1 = rows g t ∧
    (emit (last g t) (CatchUp.merge old new).1).1 = _ ∧
    2 * (b.first idx (rows g s)).1.length + 3 +
      (z.supplement (binding g s)).2 + (CatchUp.merge old new).2 +
      (emit (last g t) (CatchUp.merge old new).1).2 + 1 ≤ _
  rw [merged,emit_spec,read_rows,length_rows]
  refine ⟨rfl,rfl,?_⟩
  dsimp only [combining,b]
  omega

def replayLive (f : Generation (Key M)) (next : Table M) (x : Fin M)
    (m : Marks M) (z : Source M) (old : Fin M → Option Nat) (as : List (Item M)) : Finish M :=
  let done := replay x m z as
  let out := blend f next old done.buffer done.source.addr
  ⟨done.source, done.buffer.gone, out.keys, out.slots, done.frames + out.frames + 1⟩

theorem replayLive_spec (before : Linked f next g s) (x : Fin M) (m : Marks M)
    (chain : Chain g s is t) (rep : Range.Index.Represents g.dag g.event s idx) :
    Correct g t x m is.length
      (replayLive f next x m (Source.load g s idx x) (binding g s) (packets g is)) := by
  let as := packets g is
  let src := Source.load g s idx x
  let done := replay x m src as
  obtain ⟨ok,bound,epoch,charge⟩ := replay_spec x m src as
  have len : as.length = is.length := List.length_map _
  rw [len] at bound charge
  have ready : done.source = Source.load g t (as.foldl advance idx) x :=
    replay_value x m chain rep
  obtain ⟨keys,slots,price⟩ := blend_spec before chain rep ok bound
  let out := fun ls ↦ blend f next (binding g s) done.buffer ls
  change Correct g t x m is.length
      ⟨done.source, done.buffer.gone, (out done.source.addr).keys, (out done.source.addr).slots,
        done.frames + (out done.source.addr).frames + 1⟩
  rw [ready]
  refine ⟨(chain.metadata rep).2.2,rfl,rfl,rfl,epoch,keys,slots,?_⟩
  change done.frames + (out (last g t)).frames + 1 ≤ _
  change done.frames ≤ _ at charge
  change (out (last g t)).frames ≤ _ at price
  unfold combining sorting at price
  unfold CatchUp.budget
  omega

structure Restored (M : Nat) where
  data : Finish M
  live : Generation (Key M)
  returned : Generation (Key M)
  links : Table M
  frames : Nat

def install (f : Generation (Key M)) (next : Table M) (done : Finish M) : Restored M :=
  let built := build done.keys
  let swapped := switch f built.1
  let links := Links.wire slot next none done.keys
  ⟨done, swapped.1, swapped.2, links.1, done.frames + built.2 + links.2 + 1⟩

def mend (f : Generation (Key M)) (next : Table M) (x : Fin M)
    (m : Marks M) (z : Source M) (old : Fin M → Option Nat) (as : List (Item M)) : Restored M :=
  install f next (replayLive f next x m z old as)

def mendBudget (n h : Nat) := 8*n + 808*h + 6*(h*(h.log2+1)) + 16

structure Installed (f : Generation (Key M)) (g : Variants.C1.History (Fin M)) (t : View)
    (x : Fin M) (m : Marks M) (h : Nat) (out : Restored M) : Prop where
  data : Correct g t x m h out.data
  linked : Linked out.live out.links g t
  tag : out.live.tag = f.tag + 1
  returned : out.returned = f
  invalid : ∀ old : Handle (Key M), old.tag ≤ f.tag → resolve out.live old = none
  charge : out.frames ≤ mendBudget (Roster.roster g t).card h

theorem install_spec {x : Fin M} {m : Marks M} {h : Nat} {done : Finish M}
    (f : Generation (Key M)) (next : Table M) (ok : Correct g t x m h done) :
    Installed f g t x m h (install f next done) := by
  refine ⟨ok, ?_, rfl, rfl, (switch_spec f _).2.2, ?_⟩
  · simp only [install, ok.keys]
    exact seed _ _ _ _
  · have cost := ok.charge
    simp only [install, (build_spec _).2.2.2, (Links.wire_bound ..).1, ok.keys, length_rows]
    unfold CatchUp.budget at cost
    unfold mendBudget
    omega

theorem mend_spec (before : Linked f next g s) (x : Fin M) (m : Marks M)
    (chain : Chain g s is t) (rep : Range.Index.Represents g.dag g.event s idx) :
    Installed f g t x m is.length
      (mend f next x m (Source.load g s idx x) (binding g s) (packets g is)) :=
  install_spec f next (replayLive_spec before x m chain rep)

end BeeKEMVariants.Dynamic.RosterTree.Fast
