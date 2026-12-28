import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite simultaneous threshold estimates from SIGNED_REVIEW.md, Section 6. -/

namespace JointThreshold

open Finset

variable {J : Type*} [Fintype J]

/-- A product of nonnegative affine prices covers the threshold. -/
theorem cover (hit : J → Bool) (w : J → ℝ) (r : ℝ) (k : ℕ)
    (hr : 1 ≤ r) (hw : ∀ j, 0 ≤ w j) (hh : ∀ j, hit j = true → 1 ≤ w j) :
    (if k ≤ (univ.filter fun j ↦ hit j = true).card then (1:ℝ) else 0) ≤
      (∏ j, (1 + (r - 1) * w j)) / r ^ k := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hb (j : J) : 1 ≤ 1 + (r - 1) * w j :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (hw j))
  apply (le_div_iff₀ (pow_pos hp k)).mpr
  split
  next hk =>
    rw [one_mul]
    refine (pow_le_pow_right₀ hr hk).trans ?_
    rw [← prod_const, prod_filter]
    apply prod_le_prod₀
    · intro j _
      split
      · exact hp.le
      · exact zero_le_one
    · intro j _
      split
      next h =>
        have hmul := mul_le_mul_of_nonneg_left (hh j h) (sub_nonneg.mpr hr)
        linarith
      next => exact hb j
  next =>
    rw [zero_mul]
    exact prod_nonneg fun j _ ↦ zero_le_one.trans (hb j)

variable [DecidableEq J] {X : J → Type*} [∀ j, Fintype (X j)]

/-- Product averaging uses only independent coordinates. Each coordinate may
have a different finite set and a different probability law. -/
theorem factor (Q w : ∀ j, X j → ℝ) (r : ℝ) (hQ : ∀ j, ∑ v, Q j v = 1) :
    ∑ x : ∀ j, X j, (∏ j, Q j (x j)) * ∏ j, (1 + (r - 1) * w j (x j)) =
      ∏ j, (1 + (r - 1) * ∑ v, Q j v * w j v) := by
  have hprod := Fintype.prod_sum (fun j v ↦ Q j v * (1 + (r - 1) * w j v))
  simp only [prod_mul_distrib] at hprod
  rw [← hprod]
  apply prod_congr rfl
  intro j _
  simp only [mul_add, mul_one, sum_add_distrib, hQ]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  ring

/-- A fractional cover of joint events by threshold events yields an
explicit bound by products of one-coordinate expectations. -/
theorem simultaneous {I : Type*} [Fintype I] (Q : ∀ j, X j → ℝ)
    (F : (∀ j, X j) → ℝ) (hit : I → ∀ j, X j → Bool)
    (w : I → ∀ j, X j → ℝ) (c r : I → ℝ) (k : I → ℕ)
    (hQ : ∀ j, ∑ v, Q j v = 1) (hq : ∀ j v, 0 ≤ Q j v)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 1 ≤ r i)
    (hw : ∀ i j v, 0 ≤ w i j v)
    (hh : ∀ i j v, hit i j v = true → 1 ≤ w i j v)
    (hF : ∀ x, F x ≤ ∑ i, c i *
      (if k i ≤ (univ.filter fun j ↦ hit i j (x j) = true).card then (1:ℝ) else 0)) :
    ∑ x : ∀ j, X j, (∏ j, Q j (x j)) * F x ≤
      ∑ i, c i / (r i) ^ k i * ∏ j, (1 + (r i - 1) * ∑ v, Q j v * w i j v) := by
  calc
    _ ≤ ∑ x : ∀ j, X j, (∏ j, Q j (x j)) *
        ∑ i, c i / (r i) ^ k i * ∏ j, (1 + (r i - 1) * w i j (x j)) := by
      refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ((hF x).trans ?_)
        (prod_nonneg fun j _ ↦ hq j _)
      apply sum_le_sum
      intro i _
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (cover (fun j ↦ hit i j (x j)) (fun j ↦ w i j (x j)) (r i) (k i)
          (hr i) (fun j ↦ hw i j _) (fun j ↦ hh i j _)) (hc i)
    _ = _ := by
      conv_lhs => simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← factor Q (w i) (r i) hQ, mul_sum]
      apply sum_congr rfl
      intro x _
      exact mul_left_comm _ _ _

end JointThreshold
