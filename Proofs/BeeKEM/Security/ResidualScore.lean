module

public import Proofs.BeeKEM.Security.ResidualEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (ok : Rule m)
    {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable (b : Bool) : MeasurableSet (event ok D f B k b) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (B x) k (fun _ ↦ b)
    (fun t ↦ outside ok k (Public.visible t))).preimage (measurable_const.prodMk measurable_id)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem last (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    law μ (uniform n) (event ok D f B k false) =
      law μ (uniform n) (Position.stage (D.derivedView f B k) (outside ok k) (q+1)) := by
  rw [law, Measure.prod_apply (measurable ok D f B k false),
    Measure.prod_apply (Position.stage_past _ _ (q+1)).measurableSet]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine Eq.trans (ideal ok D f B k x) (congrArg _ ?_)
  ext t
  simp only [Position.stage, Set.mem_ofPred_eq, Set.mem_preimage, Data.derivedView,
    ((D.publicInputs x).tree_bounded k (queries x) _).last]

noncomputable def rate (b : Bool) : ℝ := (law μ (uniform n)).real (event ok D f B k b)

theorem zero_sum (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    diff (rate ok D f B k μ) =
    ∑ i : Slot q, diff (Select.slice D f B k μ (splitPlan F ok).part i 0) := by
  have once : ∀ x, (D.derivedView f B k x).Once (fun _ ↦ True) :=
    fun x ↦ (D.publicInputs x).tree_once (B x) k _
  simp only [diff, rate, first, measureReal_def, last ok D f B k μ queries]
  refine (Position.sum (outside ok k) once (law μ (uniform n)) (q+1)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mark F ok D f B k i, mark F ok D f B k i]
  exact (Position.step (accept (splitPlan F ok).part k i 0) once (law μ (uniform n)) i.val).symm

theorem sum (queries : ∀ x, Game.QueryBound (B x) (q+1)) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) =
      diff (rate ok D f B k μ) +
      ∑ i : Slot q, ∑ r : Fin L, diff (Select.slice D f B k μ (splitPlan F ok).part i r.succ) := by
  rw [Select.sum D f B k μ (splitPlan F ok).part queries, zero_sum F ok D f B k μ queries]
  simp only [Fin.sum_univ_succ (n := L), Finset.sum_add_distrib]

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem rate_bound :
    |diff (rate ok D f B k μ)| ≤ max (rate ok D f B k μ true) (rate ok D f B k μ false) := by
  rw [diff, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  constructor
  · exact (le_max_right _ _).trans (le_add_of_nonneg_left measureReal_nonneg)
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right measureReal_nonneg)

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
