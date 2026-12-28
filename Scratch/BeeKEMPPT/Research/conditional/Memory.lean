import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Memory

open scoped BigOperators

variable {ι Ω : Type} [Fintype ι]

noncomputable section

def smooth (P : ι → ι → ℝ) (s : ι → ℝ) (i : ι) : ℝ := ∑ j, P i j * s j

def pairSum (P : ι → ι → ℝ) (s F : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, P i j * (s i - s j) * (F i - F j)) / 2

theorem split (P : ι → ι → ℝ) (s F : ι → ℝ)
    (symm : ∀ i j, P i j = P j i) (row : ∀ i, ∑ j, P i j = 1) :
    ∑ i, s i * F i = pairSum P s F + ∑ i, smooth P s i * F i := by
  have h : (∑ i, ∑ j, P i j * (s i - s j) * F j) =
      -(∑ i, ∑ j, P i j * (s i - s j) * F i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symm j i]
    ring
  have k : (∑ i, ∑ j, P i j * (s i - s j) * F i) =
      ∑ i, (s i - smooth P s i) * F i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, row i, one_mul]
    rfl
  unfold pairSum
  simp_rw [mul_sub (P _ _ * (_ - _)) (F _) (F _)]
  simp_rw [Finset.sum_sub_distrib]
  rw [h, k]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

theorem discrepancy (P : ι → ι → ℝ) (s F : ι → ℝ)
    (symm : ∀ i j, P i j = P j i) (row : ∀ i, ∑ j, P i j = 1)
    (bound : ∀ i, |F i| ≤ 1) :
    |(∑ i, s i * F i) - pairSum P s F| ≤ ∑ i, |smooth P s i| := by
  rw [split P s F symm row, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bound i)

theorem supported (P : ι → ι → ℝ) (s F : ι → ℝ) (h : pairSum P s F ≠ 0) :
    ∃ i j, P i j ≠ 0 ∧ s i ≠ s j ∧ F i ≠ F j := by
  by_contra hn
  apply h
  unfold pairSum
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun i _ ↦ ?_))
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h₁ : P i j = 0
  · simp [h₁]
  by_cases h₂ : s i = s j
  · simp [h₂]
  by_cases h₃ : F i = F j
  · simp [h₃]
  exact False.elim (hn ⟨i, j, h₁, h₂, h₃⟩)

variable [Fintype Ω] [Nonempty Ω] [DecidableEq ι]

theorem fair (p : ι → ℝ) (s : Ω → ι → ℝ)
    (orth : ∀ i j, (𝔼 w, s w i * s w j) = if i = j then 1 else 0) :
    (𝔼 w, |∑ i, p i * s w i|)^2 ≤ ∑ i, (p i)^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun w ↦ |∑ i, p i * s w i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Fintype.expect_one] at h
  refine h.trans_eq ?_
  have expand (w : Ω) : (∑ i, p i * s w i)^2 =
      ∑ i, ∑ j, (p i * p j) * (s w i * s w j) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [expand]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect, orth]
  simp [pow_two]

#print axioms discrepancy
#print axioms supported
#print axioms fair

end

end BeeKEM.Research.Memory
