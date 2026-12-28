import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset
open scoped BigOperators Classical

def clip (D x : ℝ) := max (1 - 2*D) (min 1 x)

theorem clip_range {D : ℝ} (hD : 1 ≤ D) (x : ℝ) :
    1 - 2*D ≤ clip D x ∧ clip D x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_majorant {D m : ℝ} (hD : 1 ≤ D) (hm : 2*D-1 ≤ m)
    {x : ℝ} (hx : |x| ≤ m) :
    m * clip D x ≤ m + D*(x - |x|) := by
  have hmp : 0 ≤ m := by linarith
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp, sub_self, mul_zero, add_zero]
    exact mul_le_of_le_one_right hmp (clip_range hD _).2
  · rw [abs_of_nonpos hn] at hx ⊢
    rw [clip, min_eq_right (hn.trans zero_le_one)]
    rcases le_total x (1-2*D) with h | h
    · rw [max_eq_left h]
      linarith [mul_le_mul_of_nonneg_left hx (zero_le_one.trans hD)]
    · rw [max_eq_right h]
      linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hn.trans zero_le_one))]

variable {Ω J R : Type*} [Fintype Ω] [Nonempty Ω] [Fintype J] [Fintype R] {D : ℝ}

theorem clip_mean (hD : 1 ≤ D) (q : Ω → ℝ) (cent : (𝔼 w, q w) = 0)
    (dom : ∀ w, |q w| ≤ D * 𝔼 y, |q y|) : (𝔼 w, clip D (q w)) ≤ 0 := by
  let m := D * 𝔼 y, |q y|
  by_cases hm : 2*D-1 ≤ m
  · have hpos : 0 < m := by linarith
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero, mul_expect]
    refine (expect_le_expect (fun w _ ↦ clip_majorant hD hm (dom w))).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sub_distrib, cent]
    unfold m
    linarith
  · refine le_trans (b := 𝔼 w, q w) (expect_le_expect fun w _ ↦ ?_) cent.le
    refine max_le ?_ (min_le_right _ _)
    have h : |q w| ≤ m := dom w
    linarith [(abs_le.mp h).1]

structure Modes (Ω J : Type*) [Fintype Ω] where
  chi : J → Ω → ℝ
  unit : ∀ a w, |chi a w| ≤ 1
  centered : ∀ a, (𝔼 w, chi a w) = 0
  ortho : ∀ a b, (𝔼 w, chi a w * chi b w) = if a = b then 1 else 0

namespace Modes

variable (M : Modes Ω J)

def sum (b : J → ℝ) (w : Ω) := ∑ a, b a * M.chi a w

omit [Nonempty Ω] in
theorem mean (b : J → ℝ) : (𝔼 w, M.sum b w) = 0 := by
  simp only [sum, expect_sum_comm, ← mul_expect, M.centered, mul_zero, sum_const_zero]

omit [Nonempty Ω] in
theorem coefficient (b : J → ℝ) (j : J) : |b j| ≤ 𝔼 w, |M.sum b w| := by
  have recover : (𝔼 w, M.sum b w * M.chi j w) = b j := by
    simp only [sum, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect, M.ortho]
    simp
  refine (congrArg abs recover.symm).le.trans ((abs_expect_le _ _).trans
    (expect_le_expect fun w _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (M.unit j w)

omit [Nonempty Ω] in
theorem dominates (size : (Fintype.card J : ℝ) ≤ D) (b : J → ℝ) (w : Ω) :
    |M.sum b w| ≤ D * 𝔼 y, |M.sum b y| := by
  have h (j : J) : |b j * M.chi j w| ≤ 𝔼 y, |M.sum b y| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (M.unit j w)).trans (M.coefficient b j)
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ h j)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size (expect_nonneg fun _ _ ↦ abs_nonneg _)

theorem clipped (hD : 1 ≤ D) (size : (Fintype.card J : ℝ) ≤ D) (b : J → ℝ) :
    (𝔼 w, clip D (M.sum b w)) ≤ 0 :=
  clip_mean hD _ (M.mean b) (M.dominates size b)

end Modes
end Proofs.BeeKEM.Security.Balance
