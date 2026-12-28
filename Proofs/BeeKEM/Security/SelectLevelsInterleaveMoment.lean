module

public import Mathlib.MeasureTheory.Integral.Pi
public import Proofs.BeeKEM.Security.SelectLevelsInterleaveMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {r t w B : Nat}

noncomputable def discount (s : Set Ω) (x : Ω) : ℝ := 1 - s.indicator (fun _ ↦ (1/2 : ℝ)) x

omit [MeasurableSpace Ω] in
theorem product (s : Set Ω) (x : Fin t → Ω) :
    ∏ i, discount s (x i) = (1/2 : ℝ)^(slips s x).card := by
  classical
  rw [← prod_const]
  unfold slips
  rw [prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases yes : x i ∈ s <;> norm_num [discount,yes]

theorem discounted (μ : Measure Ω) [IsProbabilityMeasure μ] (ms : MeasurableSet s) :
    ∫ x, discount s x ∂μ = 1 - μ.real s / 2 := by
  unfold discount
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator ms),integral_indicator_const _ ms]
  simp only [integral_const,probReal_univ,smul_eq_mul]
  ring

theorem int_product (ms : MeasurableSet s) (t : Nat) :
    Integrable (fun x : Fin t → Ω ↦ ∏ i, discount s (x i)) (draws μ t) := by
  have each : Measurable (discount s) :=
    measurable_const.sub (measurable_const.indicator ms)
  have meas : Measurable (fun x : Fin t → Ω ↦ ∏ i, discount s (x i)) :=
    Finset.measurable_fun_prod univ fun i _ ↦ each.comp (measurable_pi_apply i)
  refine Integrable.of_bound meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [product,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem moment (ms : MeasurableSet s) (t : Nat) :
    ∫ x, (∏ i, discount s (x i)) ∂draws μ t = (1 - μ.real s / 2)^t := by
  rw [draws,integral_fintype_prod_eq_pow,discounted μ ms,Fintype.card_fin]

theorem moment_bound (ms : MeasurableSet s) (t r : Nat) :
    (draws μ t).real (passes s t r) * (1/2 : ℝ)^r ≤ (1 - μ.real s / 2)^t := by
  rw [← moment ms]
  have ok := measurable_passes ms t r
  rw [← smul_eq_mul,← integral_indicator_const _ ok]
  refine integral_mono ((integrable_const _).indicator ok) (int_product ms _) fun x ↦ ?_
  rw [product]
  by_cases yes : x ∈ passes s t r
  · rw [Set.indicator_of_mem yes]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (show (slips s x).card ≤ r from yes)
  rw [Set.indicator_of_notMem yes]
  positivity

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
