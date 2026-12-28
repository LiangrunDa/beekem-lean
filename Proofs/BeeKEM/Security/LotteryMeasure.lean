module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory

theorem measure_sum {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {M : Nat}
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω) (T : ι → Set Ω)
    (test : Ω → ι → Bool) (me : MeasurableSet E) (mt : ∀ r, MeasurableSet (T r))
    (exactly : ∀ ω ∈ E, (Finset.univ.filter fun r ↦ test ω r).card = M)
    (iff : ∀ ω r, ω ∈ T r ↔ ω ∈ E ∧ test ω r = true) :
    ∑ r, μ.real (T r) = M * μ.real E := by
  classical
  have int : ∀ r ∈ Finset.univ, Integrable ((T r).indicator (1 : Ω → ℝ)) μ :=
    fun r _ ↦ (integrable_const (1 : ℝ)).indicator (mt r)
  have point : ∀ ω, ∑ r, (T r).indicator (1 : Ω → ℝ) ω = (M : ℝ) * E.indicator 1 ω := by
    intro ω
    by_cases yes : ω ∈ E
    · simp only [Set.indicator_apply, iff, yes, true_and, Pi.one_apply, ite_true, mul_one]
      rw [Finset.sum_boole, exactly ω yes]
    · simp [iff, yes]
  simp_rw [← integral_indicator_one (μ := μ) (mt _)]
  rw [← integral_finsetSum _ int, ← integral_indicator_one (μ := μ) me,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all μ point)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
