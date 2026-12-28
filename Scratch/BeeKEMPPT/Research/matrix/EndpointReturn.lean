import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.EndpointReturn

noncomputable section

def energy (D N : ℝ) : ℝ := N ^ 2 / D

theorem recenter {D d a b e : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ d)
    (hd : d ≤ D) (he : |a - b| ≤ e) :
    |energy D a - d / D * energy d b| ≤ 2 * e := by
  have he' : 0 ≤ e := (abs_nonneg _).trans he
  by_cases hD : D = 0
  · simp [energy, hD, he']
  have hp : 0 < D := lt_of_le_of_ne ((abs_nonneg _).trans ha) (Ne.symm hD)
  have hcancel : d / D * energy d b = energy D b := by
    by_cases h : d = 0
    · have hb0 : b = 0 := abs_nonpos_iff.mp (hb.trans h.le)
      simp [energy, hb0]
    · unfold energy
      field_simp
  rw [hcancel]
  unfold energy
  rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_pos hp, div_le_iff₀ hp]
  have hs : |a + b| ≤ 2 * D :=
    (abs_add_le a b).trans (by linarith)
  calc
    _ ≤ 2 * D * e := mul_le_mul hs he (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem centered {D N : ℝ} (h : |N| ≤ D) (t : ℝ) :
    energy D N - D * (N / D - t) ^ 2 = 2 * t * N - t ^ 2 * D := by
  by_cases hd : D = 0
  · have hn : N = 0 := abs_nonpos_iff.mp (h.trans hd.le)
    simp [hd, hn, energy]
  · unfold energy
    field_simp
    ring

theorem refine {ι : Type*} (s : Finset ι) (D N : ι → ℝ)
    (h : ∀ i ∈ s, |N i| ≤ D i) :
    energy (∑ i ∈ s, D i) (∑ i ∈ s, N i) =
      ∑ i ∈ s, energy (D i) (N i) -
        ∑ i ∈ s, D i * (N i / D i - (∑ j ∈ s, N j) / (∑ j ∈ s, D j)) ^ 2 := by
  have hh : |∑ i ∈ s, N i| ≤ ∑ i ∈ s, D i :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum h)
  let t := (∑ i ∈ s, N i) / (∑ i ∈ s, D i)
  have ht := centered hh t
  rw [show (∑ i ∈ s, N i) / (∑ i ∈ s, D i) - t = 0 from sub_self t] at ht
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at ht
  rw [ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => (centered (h i hi) t).symm

theorem opposed (p q : ℝ) :
    energy (p + q) (p - q) = (p + q) - 4 * p * q / (p + q) := by
  by_cases h : p + q = 0
  · simp [energy, h]
  · unfold energy
    field_simp
    ring

end

#print axioms recenter
#print axioms refine
#print axioms opposed

end BeeKEM.Research.EndpointReturn
