module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampPrice
public import Proofs.BeeKEM.Security.SelectLevelsFoldHigh
public import Proofs.BeeKEM.Security.SelectLevelsAuthorsBetween

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Threshold

open Backtrack
open Cuts (Full price)
open TracePlan (InitialClear extra roster members SeesMember)
open Common.Pack (Labeling)

variable (d : Target.Selectors m q)

def boundary : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ ¬ (InitialClear k i t ∧
    Disjoint (frontier k i t) (extra (Varying.positive q z) i t))

def spill (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧ ¬ Paid k (L z) i t

def obstruct (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧
    ((frontier k i t).Nonempty ∨ ¬ Paid k (L z) i t)

theorem boundary_iff : RealIff q (overdue d) (boundary d) := by
  intro z k pos _ t run
  rw [overdue_iff d pos run]
  exact and_congr_right fun hit ↦ not_congr (frontier_iff run hit)

theorem between_overdue (L : Nat → Nat) : BetweenEvents q (overdue d) (rest d L) (spill d L) := by
  intro z k pos _ t run
  rw [overdue_iff d pos run]
  refine ⟨fun ⟨hit,no⟩ ↦ ⟨hit,fun good ↦ no good.1⟩,?_⟩
  rintro ⟨hit,bad⟩
  by_cases full : Full (Varying.positive q z) k (d z).2.2.1 t
  · exact .inr ⟨hit,((frontier_iff run hit).mp full).1,
      fun paid ↦ bad ⟨full,paid.bound run hit full⟩⟩
  exact .inl ⟨hit,full⟩

theorem between_initial (L : Nat → Nat) :
    BetweenEvents q (initialHit d) (rest d L) (obstruct d L) := by
  intro z k _ _ t run
  refine ⟨fun ⟨hit,no⟩ ↦ ⟨hit,fun good ↦ no ((frontier_iff run hit).mp good.1).1⟩,?_⟩
  rintro ⟨hit,bad⟩
  by_cases clear : InitialClear k (d z).2.2.1 t
  · refine .inr ⟨hit,clear,?_⟩
    rcases Finset.eq_empty_or_nonempty (frontier k (d z).2.2.1 t) with empty|some
    · exact .inr fun paid ↦ bad ((paid.empty run hit empty).mpr clear)
    exact .inl some
  exact .inl ⟨hit,clear⟩

def tracked (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧ frontier k i t = ∅ ∧ Paid k (L z) i t

theorem tracked_sub (L : Nat → Nat) : RealSub q (tracked d L) (safe d L) := by
  intro z k _ _ t run good hit
  obtain ⟨clear,empty,paid⟩ := good hit
  exact (paid.empty run hit empty).mpr clear

def oneTracked (r : Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧
    (members i t).card + ((roster i t).toRight.erase i).card ≤ r+1 ∧
    ∃ x, (∀ y, y ≠ x → SeesMember i t y) ∧
      ∀ a ∈ look i t x, a ∉ roster i t → Labeling.permitted k t a = true

theorem one_sub (r : Nat) : RealSub q (oneTracked d r) (safe d (seats q r)) := by
  intro z k _ _ t run good hit
  obtain ⟨clear,size,x,vis,ok⟩ := good hit
  have empty : frontier k (d z).2.2.1 t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨seen,miss⟩ := Finset.mem_sdiff.mp (frontier_sub ha)
    rw [one_exact run hit.2.2 vis] at seen
    have yes := ok a ((Finset.mem_union.mp seen).resolve_left miss) miss
    exact Bool.noConfusion ((mem_frontier.mp ha).1.symm.trans yes)
  exact ((one_paid run hit.2.2 vis size).empty run hit empty).mpr clear

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
