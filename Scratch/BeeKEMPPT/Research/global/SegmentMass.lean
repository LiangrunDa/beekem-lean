import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.SegmentMass

open Finset

variable {w a : ℕ → ℝ} {r : ℕ} {c : ℝ}

def factors (w a : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∏ i ∈ range r, a i * w (i+1)

theorem telescope (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hc : 0 ≤ c)
    (bound : ∀ i < r, a i * w i * c ≤ 1) :
    factors w a r * w 0 * c ^ r ≤ w r := by
  induction r with
  | zero => simp [factors]
  | succ r ih =>
    have h := ih (fun i hi ↦ bound i (Nat.lt_succ_of_lt hi))
    have step : factors w a (r+1) = factors w a r * (a r * w (r+1)) :=
      prod_range_succ _ _
    rw [step, pow_succ]
    calc
      _ = (factors w a r * w 0 * c ^ r) * (a r * c * w (r+1)) := by ring
      _ ≤ w r * (a r * c * w (r+1)) := by
        exact mul_le_mul_of_nonneg_right h (mul_nonneg (mul_nonneg (ha r) hc) (hw _))
      _ = (a r * w r * c) * w (r+1) := by ring
      _ ≤ 1 * w (r+1) := mul_le_mul_of_nonneg_right (bound r (Nat.lt_succ_self _)) (hw _)
      _ = _ := one_mul _

theorem last_window (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    {e : ℝ} (small : e ≤ 1) (budget : (r : ℝ) * e ≤ 1/2)
    (bound : ∀ i < r, a i * w i * (1-e) ≤ 1) :
    factors w a r * w 0 ≤ 2 * w r := by
  have hle : 1/2 ≤ (1-e)^r := by
    have h := one_add_mul_le_pow (a := -e) (by linarith) r
    rw [← sub_eq_add_neg] at h
    linarith
  have nn : 0 ≤ factors w a r :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (ha i) (hw _)
  have hg := mul_le_mul_of_nonneg_left hle (mul_nonneg nn (hw 0))
  linarith [hg.trans (telescope hw ha (sub_nonneg.mpr small) bound)]

theorem rare_ratio {m R η : ℝ} (hη : 0 < η) (hs : η ≤ m) :
    η * (R / m) ≤ η + |R-m| := by
  have hp : 0 < m := hη.trans_le hs
  have he : η * (R / m) = η + (η / m) * (R-m) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply (div_eq_iff hp.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    ring
  rw [he]
  exact add_le_add_right (calc
    _ ≤ (η / m) * |R-m| := mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hη.le hp.le)
    _ ≤ 1 * |R-m| := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hs) (abs_nonneg _)
    _ = _ := one_mul _) _

end Proofs.BeeKEM.SegmentMass
