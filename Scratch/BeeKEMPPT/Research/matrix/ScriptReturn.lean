import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.ScriptReturn

noncomputable section

theorem slope {g s : ℝ} (hg : 0 ≤ g) (hs : g ≤ s) :
    0 ≤ g / s ∧ g / s ≤ 1 ∧ g / s * s = g := by
  by_cases h0 : s = 0
  · have he : g = 0 := by linarith
    simp [h0, he]
  · have hp : 0 < s := lt_of_le_of_ne (hg.trans hs) (Ne.symm h0)
    exact ⟨div_nonneg hg hp.le, (div_le_iff₀ hp).mpr (by linarith), div_mul_cancel₀ g h0⟩

theorem signed {r s g a t u v : ℝ} (h : a * s = g) :
    g * t + (r - g) * u =
      a * (g * t + (s - g) * v) + (r - g) * u + (1 - a) * g * (t - v) := by
  linear_combination -v * h

private theorem center (k y : ℝ) (hk : k ≠ 0) :
    k * (y / k) ^ 2 = y ^ 2 / k := by
  field_simp

theorem positive {r s g a x y u w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : a * s = g)
    (hx : x = a * y + (r - g) * u + 2 * (1 - a) * w) :
    x ^ 2 / (2 + r) +
        a * (2 + s) * (y / (2 + s) - x / (2 + r)) ^ 2 +
        (r - g) * (u - x / (2 + r)) ^ 2 +
        2 * (1 - a) * (w - x / (2 + r)) ^ 2 =
      a * (y ^ 2 / (2 + s)) + (r - g) * u ^ 2 + 2 * (1 - a) * w ^ 2 := by
  have h1 : 2 + r ≠ 0 := by positivity
  have h2 : 2 + s ≠ 0 := by positivity
  have h3 := div_mul_cancel₀ x h1
  have h4 := div_mul_cancel₀ y h2
  rw [← center (2 + r) x h1, ← center (2 + s) y h2]
  generalize x / (2 + r) = m at h3 ⊢
  generalize y / (2 + s) = n at h4 ⊢
  linear_combination 2 * m * h3 - 2 * m * a * h4 + m ^ 2 * ha + 2 * m * hx

theorem budget {r s g a : ℝ} (ha : a * s = g) :
    (r - g) + 2 * (1 - a) = (2 + r) - a * (2 + s) := by
  linear_combination ha

theorem sum_budget (r g a W : ℕ → ℝ) (hw : W 0 = 1)
    (hs : ∀ j, a j * r (j + 1) = g j)
    (hn : ∀ j, W (j + 1) = W j * a j) (n : ℕ) :
    ∑ j ∈ Finset.range n, W j * ((r j - g j) + 2 * (1 - a j)) =
      (2 + r 0) - W n * (2 + r n) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hn, budget (hs n)]
    ring

end

#print axioms slope
#print axioms signed
#print axioms positive
#print axioms budget
#print axioms sum_budget

end BeeKEM.Research.ScriptReturn
