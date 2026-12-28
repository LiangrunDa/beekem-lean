import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Matrix

variable {ι : Type} [Fintype ι]

private theorem weighted (u t : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i, u i * t i) ^ 2 ≤ (∑ i, u i) * ∑ i, u i * t i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ ↦ hu i
  · exact fun i _ ↦ mul_nonneg (hu i) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem covariance (u t j : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hj : ∀ i, |j i| ≤ 1) :
    (∑ i, u i * t i) ^ 2 + (∑ i, u i * j i * t i) ^ 2 ≤
      ((∑ i, u i) + |∑ i, u i * j i|) * ∑ i, u i * t i ^ 2 := by
  have pos (i : ι) : 0 ≤ u i + u i * j i := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hj i)).1 (hu i)
    linarith
  have neg (i : ι) : 0 ≤ u i - u i * j i := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hj i)).2 (hu i)
    linarith
  have hp := (weighted _ t pos).trans
    (mul_le_mul_of_nonneg_right (show (∑ i, (u i + u i * j i)) ≤
       (∑ i, u i) + |∑ i, u i * j i| by
      rw [Finset.sum_add_distrib]
      exact add_le_add_right (le_abs_self _) _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (pos i) (sq_nonneg _)))
  have hn := (weighted _ t neg).trans
    (mul_le_mul_of_nonneg_right (show (∑ i, (u i - u i * j i)) ≤
       (∑ i, u i) + |∑ i, u i * j i| by
      rw [Finset.sum_sub_distrib, sub_eq_add_neg]
      exact add_le_add_right (neg_le_abs _) _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (neg i) (sq_nonneg _)))
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hp hn
  linarith only [hp, hn]

theorem gateBound (u t r s : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, |t i| ≤ 1)
    (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    (∑ i, u i * t i) ^ 2 +
        max ((∑ i, u i * r i * t i) ^ 2) ((∑ i, u i * s i * t i) ^ 2) +
        (∑ i, u i) * ∑ i, u i * (1 - t i ^ 2) ≤
      (∑ i, u i) ^ 2 + (∑ i, u i) * max |∑ i, u i * r i| |∑ i, u i * s i| := by
  have hle : (∑ i, u i * t i ^ 2) ≤ ∑ i, u i := by
    apply Finset.sum_le_sum
    intro i _
    have hi := abs_le.mp (ht i)
    apply mul_le_of_le_one_right (hu i)
    nlinarith [hi.1, hi.2]
  have one (j : ι → ℝ) (hj : ∀ i, |j i| ≤ 1) :
      (∑ i, u i * t i) ^ 2 + (∑ i, u i * j i * t i) ^ 2 +
          (∑ i, u i) * ∑ i, u i * (1 - t i ^ 2) ≤
        (∑ i, u i) ^ 2 + (∑ i, u i) * |∑ i, u i * j i| := by
    have h := covariance u t j hu hj
    have hb := mul_le_mul_of_nonneg_left hle (abs_nonneg (∑ i, u i * j i))
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith only [h, hb]
  have hA := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hu i
  rw [add_max, max_add]
  exact max_le
    ((one r hr).trans (by gcongr; exact le_max_left _ _))
    ((one s hs).trans (by gcongr; exact le_max_right _ _))

end BeeKEM.Research.Matrix

#print axioms BeeKEM.Research.Matrix.covariance
#print axioms BeeKEM.Research.Matrix.gateBound
