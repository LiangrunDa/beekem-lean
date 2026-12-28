module

public import Proofs.BeeKEM.PPT.Frontier.PathMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

open MeasureTheory
open Live.Wide.Select.Lottery.Retry (mean mean_diff)
open Batch.Path (diff)

open Classical in
theorem mean_event_bound {Ω : Type} [MeasurableSpace Ω] {n : Nat}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Fin n → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) {δ : ℝ}
    (h : ∀ ω, |(mean fun i ↦ if ω ∈ A i then (1 : ℝ) else 0) -
      (mean fun i ↦ if ω ∈ B i then (1 : ℝ) else 0)| ≤ δ) :
    |(mean fun i ↦ μ.real (A i)) - (mean fun i ↦ μ.real (B i))| ≤ δ := by
  let rate (D : Fin n → Set Ω) (ω : Ω) := mean fun i ↦ (D i).indicator (1 : Ω → ℝ) ω
  have integrate (D : Fin n → Set Ω) (ok : ∀ i, MeasurableSet (D i)) :
      Integrable (rate D) μ ∧ (∫ ω, rate D ω ∂μ) = mean (fun i ↦ μ.real (D i)) := by
    have int : ∀ i ∈ Finset.univ, Integrable ((D i).indicator (1 : Ω → ℝ)) μ :=
      fun i _ ↦ (integrable_const (1 : ℝ)).indicator (ok i)
    refine ⟨(integrable_finsetSum _ int).div_const (n : ℝ), ?_⟩
    unfold rate mean
    rw [integral_div, integral_finsetSum _ int]
    simp_rw [integral_indicator_one (ok _)]
  have bound : ∀ᵐ ω ∂μ, ‖rate A ω - rate B ω‖ ≤ δ := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simpa only [Real.norm_eq_abs, rate, Set.indicator_apply, Pi.one_apply] using h ω
  obtain ⟨ia, ea⟩ := integrate A hA
  obtain ⟨ib, eb⟩ := integrate B hB
  rw [← ea, ← eb, ← integral_sub ia ib, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const bound

theorem mean_diff_bound {n : Nat} (A B : Fin n → Bool → ℝ) {δ : ℝ}
    (h : ∀ b, |(mean fun i ↦ A i b) - (mean fun i ↦ B i b)| ≤ δ) :
    |(mean fun i ↦ diff (A i)) - (mean fun i ↦ diff (B i))| ≤ δ + δ := by
  rw [mean_diff A, mean_diff B, diff, diff, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h true) (h false))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths
