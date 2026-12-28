module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceOrder

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Buffers

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Maintained HotRoster CatchUp RosterTree RosterTree.Fast

variable {M : ℕ} {g : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List ℕ} {z : Site M} {f : ℕ → ℕ}

def workspace (z : Site M) (x : Fin M) (as : List (Item M)) :=
  let u := z.fix x as
  let base := z.store.tree
  let next := z.store.chain
  let b := (replay x z.marks z.source as).buffer
  let old := D1Pool.read z.store.pool
  let kept := livePart base next b
  let fresh := b.supplement old
  let merged := CatchUp.merge kept.1 fresh.1
  let slots := emit u.data.source.addr merged.1
  as.length + (as.length+1) + (front base next b.cap).1.length + kept.2 +
    kept.1.length + freshRoom b old + fresh.1.length + merged.1.length + merged.2 +
    slots.1.length + slots.2 + ((RosterTree.build merged.1).2 + merged.1.length+1+1) +
    refillFrames u

theorem lists (ok : Good z g s x f) (chain : Chain g s is t)
    (as : List (Item M)) (matchItems : as = (packets g is).map (moveItem f)) :
    workspace z x as ≤ 28*(Roster.roster g t).card + 21*is.length + 18 := by
  let base := z.store.tree
  let next := z.store.chain
  let idx := z.source.index
  let b := (replay x z.marks z.source as).buffer
  let batch := prepare idx (drops g s) (packets g is)
  let old := D1Pool.read z.store.pool
  let kept := livePart base next b
  let fresh := b.supplement old
  let merged := CatchUp.merge kept.1 fresh.1
  have count : as.length = is.length := by simp [matchItems,packets]
  have bounded : b.pending.length ≤ is.length := (ok.bindings as).1.trans_eq count
  have sim : Models batch b := by
    unfold b
    rw [matchItems,ok.source_eq,move_replay]
    exact (replay_spec x z.marks (Source.load g s idx x) (packets g is)).1
  have live := livePart_spec ok.ready.chain ok.index sim
  have current : (front base next b.cap).1.length ≤ (Roster.roster g t).card + is.length := by
    rw [sim.cap,front_first ok.ready.chain ok.index]
    exact (chain.reads ok.index).1
  have liveCost : kept.2 ≤ 2*((Roster.roster g t).card + is.length) + 3 := by
    change (livePart z.store.tree z.store.chain b).2 ≤ _
    rw [live]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (chain.reads ok.index).1) _
  have freshCost := candidates b old bounded
  have oldEq : old = binding g s := ok.ready.pool.same
  have eq : merged.1 = rows g t := by
    dsimp only [merged,kept,base,next,fresh]
    rw [live,oldEq,(sim.supplement (binding g s) bounded).1]
    exact (merge_spec _ _).1.trans (chain.merge_eq ok.index)
  have both : kept.1.length + fresh.1.length = (Roster.roster g t).card := by
    have perm := (merge_perm kept.1 fresh.1).length_eq
    rw [List.length_append] at perm
    exact perm.symm.trans ((congrArg List.length eq).trans (length_rows _ _))
  have mergeCost : merged.2 ≤ (Roster.roster g t).card+1 :=
    (merge_spec kept.1 fresh.1).2.trans (by rw [both])
  have len : merged.1.length = (Roster.roster g t).card := by rw [eq,length_rows]
  have last : refillFrames (z.fix x as) = 16*(Roster.roster g t).card + 4 := by
    rw [matchItems]
    exact (ok.batch chain).2.2.2.1.budget
  change as.length + (as.length+1) + (front base next b.cap).1.length + kept.2 +
    kept.1.length + freshRoom b old + fresh.1.length + merged.1.length + merged.2 +
    (emit (z.fix x as).data.source.addr merged.1).1.length +
    (emit (z.fix x as).data.source.addr merged.1).2 +
    ((RosterTree.build merged.1).2 + merged.1.length+1+1) + refillFrames (z.fix x as) ≤ _
  rw [emit_spec,(RosterTree.build_spec _).2.2.2]
  simp only [HotRoster.read,List.length_map]
  omega

end BeeKEMVariants.Dynamic.Space.Buffers
