module

public import Proofs.BeeKEM.PPT.Frontier.PoolFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

open MeasureTheory
open Live.Wide.Select.Lottery.Retry (mean)

variable {Ω : Type} [MeasurableSpace Ω] {n : Nat} (μ : Measure Ω) [IsFiniteMeasure μ]

open Classical in
private theorem mean_event_integral (A : Fin n → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    mean (fun i ↦ μ.real (A i)) =
      (∫ ω, ((Finset.univ.filter fun i ↦ ω ∈ A i).card : ℝ) ∂μ) / n := by
  have int : ∀ i ∈ Finset.univ, Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
    fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hA i)
  have count (ω : Ω) : ((Finset.univ.filter fun i ↦ ω ∈ A i).card : ℝ) =
      ∑ i, (A i).indicator (1 : Ω → ℝ) ω := by
    simp only [Set.indicator, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  simp_rw [count]
  rw [integral_finsetSum _ int]
  simp_rw [integral_indicator_one (hA _)]
  rfl

variable (A B : Fin n → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))

include hA hB

open Classical in
theorem mean_event_eq_ae (h : ∀ᵐ ω ∂μ, (Finset.univ.filter (fun i ↦ ω ∈ A i)).card =
    (Finset.univ.filter (fun i ↦ ω ∈ B i)).card) :
    mean (fun i ↦ μ.real (A i)) = mean (fun i ↦ μ.real (B i)) := by
  rw [mean_event_integral μ A hA, mean_event_integral μ B hB]
  exact congrArg (· / (n : ℝ)) (integral_congr_ae (h.mono fun _ eq ↦ congrArg Nat.cast eq))

open Classical in
theorem mean_event_eq (h : ∀ ω, (Finset.univ.filter (fun i ↦ ω ∈ A i)).card =
    (Finset.univ.filter (fun i ↦ ω ∈ B i)).card) :
    mean (fun i ↦ μ.real (A i)) = mean (fun i ↦ μ.real (B i)) :=
  mean_event_eq_ae μ A B hA hB (Filter.Eventually.of_forall h)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths
