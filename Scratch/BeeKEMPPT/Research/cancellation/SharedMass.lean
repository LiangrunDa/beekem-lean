import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.SharedMass

noncomputable section

variable {s t p q X Y : ℝ}

private theorem residual_le (hs : 0 ≤ s) (hst : s < t) (hm : t*q ≤ s*p)
    (hY : |Y| ≤ q) (X : ℝ) :
    2 * |s*X - t*Y - min s t*(X-Y)| ≤ s*p + t*q ∧
    |s*X - t*Y - min s t*(X-Y)| ≤ min s t*|p-q| := by
  rw [min_eq_left hst.le, show s*X - t*Y - s*(X-Y) = -((t-s)*Y) by ring, abs_neg,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hst.le)]
  have h := mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hst.le)
  have hq := (abs_nonneg Y).trans hY
  constructor
  · linarith [mul_nonneg hs hq]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self (p-q)) hs]

theorem common_weight (hs : 0 ≤ s) (ht : 0 ≤ t) (hX : |X| ≤ p) (hY : |Y| ≤ q)
    (hl : s < t → t*q ≤ s*p) (hr : t < s → s*p ≤ t*q) :
    2 * |s*X - t*Y - min s t*(X-Y)| ≤ s*p + t*q ∧
    |s*X - t*Y - min s t*(X-Y)| ≤ min s t*|p-q| := by
  rcases lt_trichotomy s t with h|h|h
  · exact residual_le hs h (hl h) hY X
  · subst t
    rw [min_self, show s*X - s*Y - s*(X-Y) = 0 by ring, abs_zero, mul_zero]
    exact ⟨add_nonneg (mul_nonneg hs ((abs_nonneg X).trans hX))
      (mul_nonneg hs ((abs_nonneg Y).trans hY)), mul_nonneg hs (abs_nonneg _)⟩
  · have h' := residual_le ht h (hr h) hX Y
    rw [min_comm, show s*X - t*Y - min t s*(X-Y) = -(t*Y - s*X - min t s*(Y-X)) by ring,
      abs_neg, add_comm (s*p), abs_sub_comm p]
    exact h'

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem one_batch [Nonempty ι] (B Y : ι → ℝ) (d n : ℝ)
    (hB : 𝔼 i, B i = d) (hY : 𝔼 i, Y i = d)
    (hv : 𝔼 i, (B i - Y i)^2 ≤ n/2) :
    8 * (d - 𝔼 i, min (B i) (Y i))^2 ≤ n := by
  have hr (i : ι) : |B i - Y i| = B i + Y i - 2 * min (B i) (Y i) := by
    rcases le_total (B i) (Y i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have he : (𝔼 i, |B i - Y i|) = 2 * (d - 𝔼 i, min (B i) (Y i)) := by
    simp_rw [hr]
    rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect, hB, hY]
    ring
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ |B i - Y i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Fintype.expect_one] at h
  rw [he] at h
  linarith

theorem two_batch (B Y : ι → ℝ) (d : ℝ) (hd : 0 < d)
    (hY : 𝔼 i, Y i = d)
    (hv : 𝔼 i, (Y i - 2*B i + d)^2 ≤ 5*d) :
    d - 𝔼 i, min (2*B i) (Y i) ≤ 5/4 := by
  have h : (𝔼 i, 4*d*(Y i - min (2*B i) (Y i))) ≤ 𝔼 i, (Y i - 2*B i + d)^2 := by
    apply Finset.expect_le_expect
    intro i _
    rcases le_total (2*B i) (Y i) with h | h
    · rw [min_eq_left h]
      linarith [sq_nonneg (Y i - 2*B i - d)]
    · rw [min_eq_right h, sub_self, mul_zero]
      exact sq_nonneg _
  rw [← Finset.mul_expect, Finset.expect_sub_distrib, hY] at h
  apply le_of_mul_le_mul_left _ hd
  linarith

end

end BeeKEM.SharedMass

#print axioms BeeKEM.SharedMass.common_weight
#print axioms BeeKEM.SharedMass.one_batch
#print axioms BeeKEM.SharedMass.two_batch
