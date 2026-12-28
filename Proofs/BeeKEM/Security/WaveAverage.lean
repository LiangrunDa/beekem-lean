module

public import Proofs.BeeKEM.Security.PathAverage
public import Proofs.BeeKEM.Security.PositionUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Finset Batch.Path
open scoped ENNReal

variable {h : Nat} {Ω : Type}

noncomputable def average (p : Fin h → Bool → ℝ) (b : Bool) : ℝ :=
  (∑ i, p i b) / (h : ℝ)

theorem average_signed (p : Fin h → Bool → ℝ) :
    (h : ℝ) * diff (average p) = ∑ i, diff (p i) := by
  by_cases zero : h = 0
  · subst h
    simp
  unfold average diff
  rw [← sub_div, mul_div_cancel₀ _ (by positivity : (h : ℝ) ≠ 0), sum_sub_distrib]

theorem telescope (p : Nat → ℝ) (a c : Fin h → Bool → ℝ)
    (step : ∀ i : Fin h, p i.val - p (i.val+1) = diff (a i) + diff (c i)) :
    p 0 - p h = (h : ℝ) * (diff (average a) + diff (average c)) := by
  rw [mul_add, average_signed, average_signed, ← sum_add_distrib, ← sum_range_sub' p h,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ step i

def select (f : Fin h → Bool → Ω → Bool) (b : Bool) (x : Nat × Ω) : Bool :=
  if hi : x.1 < h then f ⟨x.1, hi⟩ b x.2 else false

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem select_law (f : Fin h → Bool → Ω → Bool) (p : Fin h → Bool → ℝ)
    (meas : ∀ i b, Measurable (f i b)) (law : ∀ i b, μ.real {x | f i b x = true} = p i b)
    (b : Bool) :
    ((Position.draw h).prod μ).real {x | select f b x = true} = average p b := by
  by_cases zero : h = 0
  · subst h
    simp [select, average]
  have event : MeasurableSet {x | select f b x = true} := by
    suffices Measurable (select f b) from this (measurableSet_singleton true)
    apply measurable_from_prod_countable_right
    intro i
    by_cases hi : i < h
    · simpa only [select, dite_true, hi] using meas ⟨i, hi⟩ b
    · simp only [select, dite_eq_right hi]
      exact measurable_const
  rw [measureReal_def, Measure.prod_apply event, Position.draw,
    max_eq_left (by omega : 1 ≤ h), Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_range,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), average, div_eq_mul_inv, mul_comm,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simpa only [Set.preimage, Set.mem_ofPred_eq, select, dite_eq_left i.isLt, measureReal_def]
    using law i b

end Proofs.BeeKEM.Security.Wave
