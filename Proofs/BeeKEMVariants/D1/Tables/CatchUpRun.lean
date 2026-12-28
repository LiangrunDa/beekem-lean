module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpCombine

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

structure Finish (M : Nat) where
  source : Source M
  marks : Marks M
  keys : List (Key M)
  slots : List Nat
  frames : Nat

def run (x : Fin M) (m : Marks M) (z : Source M) (old : Fin M → Option Nat)
    (xs : List (Key M)) (as : List (Item M)) : Finish M :=
  let done := replay x m z as
  let out := combine z.index old xs done.buffer done.source.addr
  ⟨done.source,done.buffer.gone,out.keys,out.slots,done.frames+out.frames+1⟩

def budget (n h : Nat) := 4*n + 808*h + 6*(h*(h.log2+1)) + 12

structure Correct (g : Variants.C1.History (Fin M)) (t : View) (x : Fin M) (m : Marks M)
    (h : Nat) (out : Finish M) : Prop where
  index : Range.Index.Represents g.dag g.event t out.source.index
  count : out.source.count = drops g t
  addr : out.source.addr = last g t
  self : out.source.self = Threshold.tau g.dag g.event t x
  epoch : out.marks.epoch = m.epoch + 1
  keys : out.keys = rows g t
  slots : out.slots = Stage.listAt g t
  charge : out.frames ≤ budget (Roster.roster g t).card h

theorem run_spec (x : Fin M) (m : Marks M) (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    Correct g t x m is.length
      (run x m (Source.load g s idx x) (binding g s) (rows g s) (packets g is)) := by
  let as := packets g is
  let z := Source.load g s idx x
  let done := replay x m z as
  obtain ⟨ok,bound,epoch,charge⟩ := replay_spec x m z as
  have len : as.length = is.length := List.length_map _
  rw [len] at bound charge
  have ready : done.source = Source.load g t (as.foldl advance idx) x :=
    replay_value x m chain rep
  obtain ⟨keys,slots,price⟩ := combine_spec chain rep ok bound
  have good := (chain.metadata rep).2.2
  unfold run
  change Correct g t x m is.length
      ⟨done.source,done.buffer.gone,
        (combine idx (binding g s) (rows g s) done.buffer done.source.addr).keys,
        (combine idx (binding g s) (rows g s) done.buffer done.source.addr).slots,
        done.frames+(combine idx (binding g s) (rows g s) done.buffer done.source.addr).frames+1⟩
  rw [ready]
  refine ⟨good,rfl,rfl,rfl,epoch,keys,slots,?_⟩
  change done.frames + (combine idx (binding g s) (rows g s) done.buffer (last g t)).frames + 1 ≤ _
  change done.frames ≤ _ at charge
  change (combine idx (binding g s) (rows g s) done.buffer (last g t)).frames ≤ _ at price
  unfold combining sorting at price
  unfold budget
  omega

theorem arbitrary_order (rep : Range.Index.Represents g.dag g.event s idx)
    (x : Fin M) (m : Marks M) (sub : t ⊆ g.seen) (hc : g.dag.Closed s) (ht : g.dag.Closed t)
    (incl : s ⊆ t) (top : Boundary.Topo g.dag (t \ s) is) :
    Correct g t x m (t \ s).card
      (run x m (Source.load g s idx x) (binding g s) (rows g s) (packets g is)) := by
  have only (j : Nat) (mem : j ∈ is) : j ∉ s := by
    have hit : j ∈ t \ s := top.listed ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_sdiff.mp hit).2
  have eq : s ∪ is.toFinset = t := by
    rw [top.listed]
    ext j
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun m ↦ incl m) And.left,
      fun h ↦ or_iff_not_imp_left.mpr fun miss ↦ ⟨h,miss⟩⟩
  have chain := chain_of_order sub ht hc top.order top.nodup only eq
  rw [← top.listed,List.toFinset_card_of_nodup top.nodup]
  exact run_spec x m chain rep

theorem delivery {state : Ledger.State (Fin M)} {r : Request (Fin M)}
    (rep : Range.Index.Represents state.hist.dag state.hist.event (state.hist.inbox x) idx)
    (hit : Ledger.plan state r = .receive x i) (m : Marks M)
    (top : Boundary.Topo state.hist.dag
      ((state.hist.inbox x ∪ state.hist.dag.atEvent i) \ state.hist.inbox x) is) :
    let g := state.hist
    let s := g.inbox x
    let h := (Ledger.step state r).hist
    let t := h.inbox x
    Correct h t x m (t \ s).card
      (run x m (Source.load g s idx x) (binding g s) (rows g s) (packets g is)) := by
  obtain ⟨_,_,known,_,eq,_⟩ := Ledger.receive_origin hit
  rw [eq]
  have sub : (state.hist.receive x i).inbox x ⊆ state.hist.seen := (state.hist.receive x i).sub x
  have closed : state.hist.dag.Closed ((state.hist.receive x i).inbox x) :=
    (state.hist.receive x i).localClosed x
  have incl : state.hist.inbox x ⊆ (state.hist.receive x i).inbox x := by
    rw [History.receive_inbox _ _ _ known]
    exact Finset.subset_union_left
  rw [← History.receive_inbox _ _ _ known] at top
  obtain ⟨index,count,addr,self,epoch,keys,slots,cost⟩ :=
    arbitrary_order rep x m sub (state.hist.localClosed x) closed incl top
  exact ⟨index,count,addr,self,epoch,keys,slots,cost⟩

end BeeKEMVariants.Dynamic.CatchUp
