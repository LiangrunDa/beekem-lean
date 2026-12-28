module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCost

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

open Subview
open Cuts (Full price)
open TracePlan (InitialClear extra roster members SeesMember)
open Common.Pack (Labeling)

variable (d : Target.Selectors m q)

def affordableViews (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧ Subview.stop k i t = ∅ ∧ Subview.Fits k (L z) i t

def wideViews (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧ ¬ Subview.Fits k (L z) i t

def failedViews (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧
    ((Subview.stop k i t).Nonempty ∨ ¬ Subview.Fits k (L z) i t)

theorem wide_spill (L : Nat → Nat) : RealSub q (wideViews d L) (spill d L) := by
  intro z k _ _ t run bad
  obtain ⟨hit,clear,no⟩ := bad
  exact ⟨hit,clear,fun paid ↦ no (fits_of_paid run hit clear paid)⟩

theorem failed_obstruct (L : Nat → Nat) : RealSub q (failedViews d L) (obstruct d L) := by
  intro z k _ _ t run bad
  obtain ⟨hit,clear,stop|high⟩ := bad
  · exact ⟨hit,clear,.inl (stop.mono stop_sub)⟩
  exact ⟨hit,clear,.inr fun paid ↦ high (fits_of_paid run hit clear paid)⟩

theorem between_wide (L : Nat → Nat) : BetweenEvents q (overdue d) (rest d L) (wideViews d L) := by
  intro z k pos _ t run
  rw [overdue_iff d pos run]
  refine ⟨fun ⟨hit,no⟩ ↦ ⟨hit,fun good ↦ no good.1⟩,?_⟩
  rintro ⟨hit,bad⟩
  by_cases full : Full (Varying.positive q z) k (d z).2.2.1 t
  · exact .inr ⟨hit,((stop_iff run hit).mp full).1,fun ok ↦ bad ⟨full,ok.price run hit full⟩⟩
  exact .inl ⟨hit,full⟩

theorem between_failed (L : Nat → Nat) :
    BetweenEvents q (initialHit d) (rest d L) (failedViews d L) := by
  intro z k pos le t run
  refine ⟨(between_initial d L z k pos le t run).1,?_⟩
  rintro ⟨hit,bad⟩
  by_cases clear : InitialClear k (d z).2.2.1 t
  · refine .inr ⟨hit,clear,?_⟩
    rcases Finset.eq_empty_or_nonempty (Subview.stop k (d z).2.2.1 t) with empty|some
    · exact .inr fun paid ↦ bad ((paid.light run hit empty).mpr clear)
    exact .inl some
  exact .inl ⟨hit,clear⟩

theorem views_sub (L : Nat → Nat) : RealSub q (affordableViews d L) (safe d L) := by
  intro z k _ _ t run good hit
  obtain ⟨clear,empty,paid⟩ := good hit
  exact (paid.light run hit empty).mpr clear

variable (w r n : Nat)

def narrowViews : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → InitialClear k i t ∧ Subview.stop k i t = ∅ ∧
    Width i t w r ∧ (omissions i t).card ≤ n

theorem narrow_sub :
    RealSub q (narrowViews d w r n) (safe d (seats q (allowance w r n))) := by
  intro z k _ _ t run good hit
  obtain ⟨clear,empty,width,depth⟩ := good hit
  exact ((fits_width run hit.2.2 width depth).light run hit empty).mpr clear

def tooWide : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t ∧ InitialClear k i t ∧
    ¬ (Width i t w r ∧ (omissions i t).card ≤ n)

theorem between_size :
    BetweenEvents q (overdue d) (rest d (seats q (allowance w r n))) (tooWide d w r n) := by
  intro z k pos le t run
  obtain ⟨left,right⟩ := between_wide d (seats q (allowance w r n)) z k pos le t run
  refine ⟨left,fun bad ↦ (right bad).imp_right ?_⟩
  rintro ⟨hit,clear,no⟩
  exact ⟨hit,clear,fun ⟨width,depth⟩ ↦ no (fits_width run hit.2.2 width depth)⟩

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
