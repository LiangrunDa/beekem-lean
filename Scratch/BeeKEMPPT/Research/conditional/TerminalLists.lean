import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.TerminalLists

open Finset
open scoped BigOperators

noncomputable section

variable {X Z T : Type} [Fintype X] [Fintype Z] [Fintype T]

def collision (v : X → Z → T → ℝ) :=
  𝔼 x, 𝔼 z, 𝔼 z', ∑ t, v x z t * v x z' t

theorem squares (v : X → Z → T → ℝ) :
    collision v = 𝔼 x, ∑ t, (𝔼 z, v x z t) ^ 2 := by
  unfold collision
  apply expect_congr rfl
  intro x _
  simp_rw [expect_sum_comm, sq, Fintype.expect_mul_expect]

variable [Nonempty X]

theorem projected (u : X → T → ℝ) (v : X → Z → T → ℝ)
    (K : ℝ) (size : ∀ x, ∑ t, (u x t)^2 ≤ K) :
    (𝔼 x, 𝔼 z, ∑ t, u x t * v x z t)^2 ≤ K * collision v := by
  rw [squares, mul_expect]
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun x ↦ 𝔼 z, ∑ t, u x t * v x z t) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_one] at h
  refine h.trans (expect_le_expect fun x _ ↦ ?_)
  rw [expect_sum_comm]
  simp_rw [← mul_expect]
  refine (sum_mul_sq_le_sq_mul_sq univ (u x) (fun t ↦ 𝔼 z, v x z t)).trans ?_
  exact mul_le_mul_of_nonneg_right (size x) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem intersect [DecidableEq T] (u v : T → ℝ) (t₀ : T) (score : ℝ)
    (covered : Prop) [Decidable covered]
    (unique : ∀ t, t ≠ t₀ → u t * v t = 0)
    (hit : u t₀ * v t₀ = if covered then score else 0) :
    (∑ t, u t * v t) = if covered then score else 0 := by
  rw [sum_eq_single_of_mem t₀ (mem_univ _) (fun t _ hn ↦ unique t hn)]
  exact hit

theorem risk (u : X → T → ℝ) (v : X → Z → T → ℝ) (score : X → Z → ℝ)
    (covered : X → Z → Prop) [∀ x z, Decidable (covered x z)]
    (hit : ∀ x z, (∑ t, u x t * v x z t) = if covered x z then score x z else 0)
    (K : ℝ) (size : ∀ x, ∑ t, (u x t)^2 ≤ K) :
    (max ((𝔼 x, 𝔼 z, score x z) -
        (𝔼 x, 𝔼 z, if covered x z then 0 else max (score x z) 0)) 0)^2
      ≤ K * collision v := by
  let r := 𝔼 x, 𝔼 z, ∑ t, u x t * v x z t
  have hp : (𝔼 x, 𝔼 z, score x z) -
        (𝔼 x, 𝔼 z, if covered x z then 0 else max (score x z) 0) ≤ r := by
    rw [← expect_sub_distrib]
    apply expect_le_expect
    intro x _
    rw [← expect_sub_distrib]
    apply expect_le_expect
    intro z _
    rw [hit]
    by_cases h : covered x z
    · simp [h]
    · simp [h]
  have hle := max_le (hp.trans (le_abs_self r)) (abs_nonneg r)
  refine ((sq_le_sq₀ (le_max_right _ _) (abs_nonneg r)).mpr hle).trans ?_
  rw [sq_abs]
  exact projected u v K size

variable [Nonempty Z]

private theorem mean_square {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ ↦ (1 : ℝ))

def kernel (v : X → Z → T → ℝ) (z z' : Z) :=
  𝔼 x, ∑ t, v x z t * v x z' t

omit [Nonempty X] [Nonempty Z] in
theorem transfer (v : X → Z → T → ℝ) (w : Z → ℝ) :
    collision (fun x z t ↦ w z * v x z t) =
    𝔼 z, 𝔼 z', w z * w z' * kernel v z z' := by
  unfold collision
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro z' _
  rw [kernel, mul_expect]
  apply expect_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem four (u : X → T → ℝ) (v : X → Z → T → ℝ) (w : Z → ℝ)
    (K : ℝ) (size : ∀ x, ∑ t, (u x t)^2 ≤ K) (hw : ∀ z, |w z| ≤ 1) :
    (𝔼 x, 𝔼 z, ∑ t, u x t * (w z * v x z t))^4 ≤
    K^2 * 𝔼 z, 𝔼 z', 𝔼 x, 𝔼 x',
      (∑ t, v x z t * v x z' t) * (∑ t, v x' z t * v x' z' t) := by
  have h := projected u (fun x z t ↦ w z * v x z t) K size
  rw [transfer] at h
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine ((sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h)).mpr h).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((mean_square _).trans ?_) (sq_nonneg _)
  apply expect_le_expect
  intro z _
  refine (mean_square _).trans (expect_le_expect fun z' _ ↦ ?_)
  have hww : |w z * w z'| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hw z) (hw z') (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have hs : (w z * w z')^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hww
  rw [mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _) hs).trans_eq ?_
  rw [kernel, sq, Fintype.expect_mul_expect]

omit [Nonempty X] [Nonempty Z] in
theorem diagonal (v : X → Z → T → ℝ) (w : Z → T → ℝ) :
    collision (fun x z t ↦ w z t * v x z t) =
    𝔼 z, 𝔼 z', ∑ t, w z t * w z' t * (𝔼 x, v x z t * v x z' t) := by
  unfold collision
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro z' _
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro t _
  rw [mul_expect]
  exact expect_congr rfl fun _ _ ↦ by ring

theorem joint (u : X → T → ℝ) (v : X → Z → T → ℝ) (w : Z → T → ℝ)
    (K L : ℝ) (hu : ∀ x, ∑ t, (u x t)^2 ≤ K)
    (hw : ∀ z, ∑ t, (w z t)^2 ≤ L) (hw' : ∀ z t, |w z t| ≤ 1) :
    (𝔼 x, 𝔼 z, ∑ t, u x t * (w z t * v x z t))^4 ≤
    K^2 * (L * 𝔼 z, 𝔼 z', 𝔼 x, 𝔼 x', ∑ t,
      (v x z t * v x z' t) * (v x' z t * v x' z' t)) := by
  have h := projected u (fun x z t ↦ w z t * v x z t) K hu
  rw [diagonal] at h
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine ((sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h)).mpr h).trans ?_
  rw [mul_pow, mul_expect]
  refine mul_le_mul_of_nonneg_left ((mean_square _).trans ?_) (sq_nonneg _)
  apply expect_le_expect
  intro z _
  rw [mul_expect]
  refine (mean_square _).trans (expect_le_expect fun z' _ ↦ ?_)
  simp_rw [expect_sum_comm]
  have hx : ∑ t, (w z t * w z' t)^2 ≤ L := by
    refine (sum_le_sum fun t _ ↦ ?_).trans (hw z)
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hw' z' t)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun t ↦ w z t * w z' t)
    (fun t ↦ 𝔼 x, v x z t * v x z' t)).trans ?_
  refine (mul_le_mul_of_nonneg_right hx (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_
  simp only [sq, Fintype.expect_mul_expect]

#print axioms projected
#print axioms intersect
#print axioms risk
#print axioms four
#print axioms joint

end

end BeeKEM.Research.TerminalLists
