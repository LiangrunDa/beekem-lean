module

public import Proofs.BeeKEM.Security.PhaseLearningHeldOut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {α ι : Type} {t : Nat}

def Seen (report : α → ι → Prop) (y : Fin t → α) (x : α) : Prop :=
  ∀ i, report x i → ∃ j, report (y j) i

theorem seen_limit [Fintype ι] (report : α → ι → Prop) (t : Nat) :
    Limit Set.univ (Seen (t := t) report) (Fintype.card ι) := by
  classical
  intro x s bad
  have have_private (a : s) : ∃ i, report (x a) i ∧
      ∀ j, ¬report (omitAt a.val x j) i := by
    have miss := (bad a a.property).2
    unfold Seen at miss
    push Not at miss
    exact miss
  choose key ok using have_private
  have inj : Function.Injective key := by
    intro a b same
    by_contra ne
    obtain ⟨j,eq⟩ := Fin.exists_succAbove_eq (mt Subtype.ext ne)
    apply (ok b).2 j
    rw [omitAt,eq,← same]
    exact (ok a).1
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

theorem seen_limit_on (report : α → ι → Prop) (keys : Finset ι) (t : Nat)
    (valid : ∀ x i, report x i → i ∈ keys) :
    Limit Set.univ (Seen (t := t) report) keys.card := by
  intro x s bad
  let R (x : α) (i : keys) := report x i.val
  have le := seen_limit R t x s (by
    intro a ha
    refine ⟨Set.mem_univ _,fun yes ↦ (bad a ha).2 ?_⟩
    exact fun i h ↦ yes ⟨i,valid (x a) i h⟩ h)
  simpa only [Fintype.card_coe] using le

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
