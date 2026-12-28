module

public import Proofs.BeeKEM.Security.RetryMenu
public import Proofs.BeeKEM.Security.LotteryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def mean (p : Fin u → ℝ) : ℝ := (∑ s, p s) / u

theorem mean_diff (p : Fin u → Bool → ℝ) :
    mean (fun s ↦ diff (p s)) = diff (fun b ↦ mean (fun s ↦ p s b)) := by
  simp only [mean,diff,Finset.sum_sub_distrib,sub_div]

theorem mean_const (pos : 0 < u) (c : ℝ) : mean (fun _ : Fin u ↦ c) = c := by
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by positivity : (u : ℝ) ≠ 0)

theorem endpoints (pos : 0 < u) {δ : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (T : Fin u → Set Ω)
    (me : MeasurableSet E) (mt : ∀ s, MeasurableSet (T s))
    (point : ∀ᵐ x ∂μ, let y := (∑ s, (T s).indicator (1 : Ω → ℝ) x) -
        (u : ℝ) * E.indicator 1 x
      0 ≤ y ∧ y ≤ (u : ℝ) * δ) :
    0 ≤ mean (fun s ↦ μ.real (T s)) - μ.real E ∧
      mean (fun s ↦ μ.real (T s)) - μ.real E ≤ δ := by
  let X := fun x ↦ (∑ s, (T s).indicator (1 : Ω → ℝ) x) - (u : ℝ) * E.indicator 1 x
  have int : ∀ s ∈ Finset.univ, Integrable ((T s).indicator (1 : Ω → ℝ)) μ :=
    fun s _ ↦ (integrable_const (1 : ℝ)).indicator (mt s)
  have left := integrable_finsetSum _ int
  have right : Integrable (fun x ↦ (u : ℝ) * E.indicator (1 : Ω → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator me).const_mul _
  have eq : (∫ x, X x ∂μ) = (∑ s, μ.real (T s)) - (u : ℝ) * μ.real E := by
    dsimp only [X]
    rw [integral_sub left right, integral_finsetSum _ int, integral_const_mul,
      integral_indicator_one me]
    simp_rw [integral_indicator_one (mt _)]
  have nonneg : 0 ≤ ∫ x, X x ∂μ := integral_nonneg_of_ae (point.mono fun _ h ↦ h.1)
  have bound : (∫ x, X x ∂μ) ≤ (u : ℝ) * δ := by
    simpa using integral_mono_ae (left.sub right) (integrable_const ((u : ℝ)*δ))
      (point.mono fun _ h ↦ h.2)
  rw [eq] at nonneg bound
  have hu : 0 < (u : ℝ) := by positivity
  unfold mean
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hu).mpr (by linarith)),
    sub_le_iff_le_add.mpr ((div_le_iff₀ hu).mpr (by linarith))⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
