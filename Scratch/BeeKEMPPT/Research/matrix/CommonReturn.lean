import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.CommonReturn

noncomputable section

def variation (p t u : ℝ) : ℝ := p * (1 - p) * (t + u) ^ 2

theorem signed (p t u : ℝ) :
    (1 - p) * t + p * u =
      (1 - 2 * p) * ((1 - p) * t - p * u) + 2 * p * (1 - p) * (t + u) := by
  ring

theorem square (p t u : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ((1 - p) * t + p * u) ^ 2 ≤
      |1 - 2 * p| * ((1 - p) * t - p * u) ^ 2 +
      (1 + |1 - 2 * p|) * variation p t u := by
  unfold variation
  rcases le_total (2 * p) 1 with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * p)]
    nlinarith only [mul_nonneg (mul_nonneg hp
      (by linarith : 0 ≤ 1 - 2 * p)) (sq_nonneg u)]
  · rw [abs_of_nonpos (by linarith : 1 - 2 * p ≤ 0)]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq)
      (by linarith : 0 ≤ 2 * p - 1)) (sq_nonneg t)]

theorem mass (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (1 + |1 - 2 * p|) * (p * (1 - p)) ≤ 1 - |1 - 2 * p| := by
  have ha : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hq)
  calc
    _ ≤ 2 * (p * (1 - p)) := mul_le_mul_of_nonneg_right (by linarith) hb
    _ ≤ _ := by
      rcases le_total (2 * p) 1 with h | h
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * p)]
        nlinarith [sq_nonneg p]
      · rw [abs_of_nonpos (by linarith : 1 - 2 * p ≤ 0)]
        nlinarith [sq_nonneg (1 - p)]

theorem sum_budget (w a : ℕ → ℝ) (h : w 0 = 1)
    (hw : ∀ j, w (j + 1) = w j * a j) (n : ℕ) :
    ∑ j ∈ Finset.range n, w j * (1 - a j) = 1 - w n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hw]
    ring

theorem active_square (p q t u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let a := |q - p| / (p + q)
    ((q * t + p * u) ^ 2 +
      if p ≤ q then 2*p*(q-p)*u^2 else 2*q*(p-q)*t^2) =
      a * (q*t-p*u)^2 + (1+a) * (p*q*(t+u)^2) := by
  dsimp only
  by_cases h : p + q = 0
  · have hx : p = 0 := by linarith
    have hy : q = 0 := by linarith
    simp [hx, hy]
  by_cases he : p ≤ q
  · rw [ite_eq_left he, abs_of_nonneg (sub_nonneg.mpr he)]
    field_simp
    ring
  · rw [ite_eq_right he, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge he))]
    field_simp
    ring

theorem clipped (p q y c δ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < δ) (hy : y^2 ≤ (p + q)^2) (hc : c ≤ (p + q)^2) (hc0 : 0 ≤ c) :
    let a := |q-p| / (p + q)
    let b := |q-p| / max (p + q) δ
    a * y^2 + (1+a)*c ≤ b * y^2 + (1+b)*c + 2*δ^2 := by
  dsimp only
  rcases le_total δ (p + q) with h | h
  · rw [max_eq_left h]
    linarith [sq_nonneg δ]
  · rw [max_eq_right h]
    have ha : |q-p| / (p + q) ≤ 1 := by
      by_cases h0 : p + q = 0
      · simp [h0]
      · rw [div_le_iff₀ (by positivity : 0 < p + q), one_mul]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hb : 0 ≤ |q-p| / δ := div_nonneg (abs_nonneg _) hd.le
    have hx := mul_le_mul_of_nonneg_right
      (show |q-p| / (p + q) - |q-p| / δ ≤ 1 by linarith)
      (add_nonneg (sq_nonneg y) hc0)
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ δ + (p + q) by positivity)]

end

#print axioms signed
#print axioms square
#print axioms mass
#print axioms sum_budget
#print axioms active_square
#print axioms clipped

end BeeKEM.Research.CommonReturn
