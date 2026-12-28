import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Slope

noncomputable section

def overlap (p q : ℝ) : ℝ := 2 * p * q / (p + q)

theorem piece {p q a b L : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |(p * a - q * b) - overlap p q * (a - b)| ≤ L * |p - q| := by
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · have p0 : p = 0 := by linarith
    have q0 : q = 0 := by linarith
    simp [p0, q0, overlap]
  have bound : |(p * a + q * b) / (p + q)| ≤ L := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    nlinarith [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hq]
  have factor : (p * a - q * b) - overlap p q * (a - b) =
      (p * a + q * b) / (p + q) * (p - q) := by
    unfold overlap
    field_simp
    ring
  rw [factor, abs_mul]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

theorem weighted {ι : Type} [Fintype ι] (w p q a b L : ι → ℝ) (D rest : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, |a i| ≤ L i) (hb : ∀ i, |b i| ≤ L i)
    (hD : D = rest + ∑ i, w i * (p i * a i - q i * b i)) :
    |D - (rest + ∑ i, w i * (overlap (p i) (q i) * (a i - b i)))| ≤
      ∑ i, w i * (L i * |p i - q i|) := by
  rw [hD, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (piece (hp i) (hq i) (ha i) (hb i)) (hw i)

end

#print axioms piece
#print axioms weighted

end BeeKEM.Research.Slope
