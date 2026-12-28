import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped RealInnerProductSpace

namespace BeeKEM.Review
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem joint_regret (η : ℝ) (hη : 0 ≤ η) (h d : ℕ → H)
    (F : ℕ → H → ℝ) (zero : h 0 = 0)
    (step : ∀ t, h (t+1) = h t + η • d t)
    (bound : ∀ t, ‖d t‖ ≤ 2)
    (witness : ∀ t y, F t (h t) - F t y ≤ -⟪h t - y, d t⟫)
    (k : ℕ) (y : H) :
    2 * η * (∑ t ∈ range k, (F t (h t) - F t y)) + ‖h k - y‖ ^ 2 ≤
    ‖y‖ ^ 2 + 4 * k * η ^ 2 := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    have e : ‖d k‖^2 ≤ 4 := by
      nlinarith [norm_nonneg (d k), bound k]
    have f := mul_le_mul_of_nonneg_left e (sq_nonneg η)
    have g := mul_le_mul_of_nonneg_left (witness k y) hη
    rw [sum_range_succ, step, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, Nat.cast_succ]
    linarith

theorem joint_support (η : ℝ) (hη : 0 ≤ η) (h u v : ℕ → H)
    (F : ℕ → H → ℝ) (a b : ℕ → ℝ) (zero : h 0 = 0)
    (step : ∀ t, h (t+1) = h t + η • (u t - v t))
    (hu : ∀ t, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1)
    (upper : ∀ t, F t (h t) ≤ (a t - ⟪h t, u t⟫) + (b t + ⟪h t, v t⟫))
    (lower : ∀ t y, (a t - ⟪y, u t⟫) + (b t + ⟪y, v t⟫) ≤ F t y)
    (k : ℕ) (y : H) :
    2 * η * ((∑ t ∈ range k, F t (h t)) - ∑ t ∈ range k, F t y)
       ≤ ‖y‖ ^ 2 + 4 * k * η ^ 2 := by
  rw [← sum_sub_distrib]
  refine le_trans (le_add_of_nonneg_right (sq_nonneg ‖h k - y‖))
    (joint_regret η hη h (fun t ↦ u t - v t) F zero step ?_ ?_ k y)
  · intro t
    exact (norm_sub_le _ _).trans (by linarith [hu t, hv t])
  · intro t z
    simp only [inner_sub_right, inner_sub_left]
    linarith [upper t, lower t z]

end BeeKEM.Review
