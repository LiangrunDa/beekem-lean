module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpReplay

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

variable {b : Batch M} {z : Buffer M} {xs : List (Key M)} {as : List (Item M)}

def survivors (z : Buffer M) (idx : Range.Index) (xs : List (Key M)) :=
  let initial := cut true idx.n z.cap xs
  let passed := select (fun k ↦ !z.gone.hit (user k)) initial.1
  (passed.1,initial.2 + passed.2 + 1)

theorem Models.survivors (ok : Models b z) (idx : Range.Index) (xs : List (Key M)) :
    CatchUp.survivors z idx xs =
      (b.keep idx xs,(b.first idx xs).2 + (b.first idx xs).1.length + 2) := by
  have same (k : Key M) : (!z.gone.hit (user k)) = decide (user k ∉ b.gone) := by
    have neg (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
    rw [Bool.eq_iff_iff,neg,ok.gone,decide_eq_true_eq]
  simp only [CatchUp.survivors,ok.cap,select_spec,same,Batch.keep,Batch.first]
  exact congrArg (Prod.mk _) (by omega)

def emit (ls : Fin M → Nat) : List (Key M) → List Nat × Nat
  | [] => ([],1)
  | k::ks =>
    let out := emit ls ks
    (ls (user k)::out.1,out.2+1)

theorem emit_spec (ls : Fin M → Nat) (xs : List (Key M)) :
    emit ls xs = (HotRoster.read ls xs,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp [emit,ih,HotRoster.read]

structure Output (M : Nat) where
  keys : List (Key M)
  slots : List Nat
  frames : Nat

def combine (idx : Range.Index) (old : Fin M → Option Nat) (xs : List (Key M))
    (z : Buffer M) (ls : Fin M → Nat) : Output M :=
  let live := survivors z idx xs
  let fresh := z.supplement old
  let out := merge live.1 fresh.1
  let slots := emit ls out.1
  ⟨out.1,slots.1,live.2+fresh.2+out.2+slots.2+1⟩

def combining (n h : Nat) := 4*n + 4*h + sorting h + 8

theorem combine_spec (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (ok : Models (prepare idx (drops g s) (packets g is)) z) (bound : z.pending.length ≤ is.length) :
    let out := combine idx (binding g s) (rows g s) z (last g t)
    out.keys = rows g t ∧ out.slots = Stage.listAt g t ∧
      out.frames ≤ combining (Roster.roster g t).card is.length := by
  let b := prepare idx (drops g s) (packets g is)
  let old := b.keep idx (rows g s)
  let new := b.extra (binding g s)
  obtain ⟨first,stop,_⟩ := chain.reads rep
  obtain ⟨part,extra⟩ := ok.supplement (binding g s) bound
  have merged : (merge old new).1 = rows g t := (merge_spec old new).1.trans (chain.merge_eq rep)
  have total := (merge_perm old new).length_eq
  rw [merged,length_rows,List.length_append] at total
  have cost := (merge_spec old new).2
  rw [← total] at cost
  dsimp only [combine]
  rw [ok.survivors,part]
  change (merge old new).1 = rows g t ∧ (emit (last g t) (merge old new).1).1 = _ ∧
    (b.first idx (rows g s)).2 + (b.first idx (rows g s)).1.length + 2 +
      (z.supplement (binding g s)).2 + (merge old new).2 + (emit (last g t) (merge old new).1).2
      + 1 ≤ _
  rw [merged,emit_spec,read_rows,length_rows]
  dsimp only
  refine ⟨rfl,rfl,?_⟩
  unfold combining
  dsimp only [b]
  omega

end BeeKEMVariants.Dynamic.CatchUp
