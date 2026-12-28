import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Cover

open Finset
open scoped BigOperators NNReal

variable {F Y R A : Type} [Fintype F] [Fintype Y] [Fintype R] [Fintype A]

def joint (g : F → Y → ℝ) : ℝ :=
  𝔼 y, 𝔼 z, |𝔼 f, g f y * g f z|

theorem joint_bound (g : F → Y → ℝ) (w : Y → ℝ) (hw : ∀ y, |w y| ≤ 1) :
    (𝔼 f, (𝔼 y, w y * g f y)^2) ≤ joint g := by
  simp only [sq, expect_mul_expect]
  rw [expect_comm, joint]
  refine expect_le_expect fun y _ => ?_
  rw [expect_comm]
  refine expect_le_expect fun z _ => ?_
  simp_rw [mul_mul_mul_comm (w y) _ (w z), ← mul_expect]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have h : |w y| * |w z| ≤ 1 :=
    (mul_le_mul (hw y) (hw z) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  exact mul_le_of_le_one_left (abs_nonneg _) h

def hit (c : R → Bool) (r : R) : ℝ := if c r then 1 else 0

def prob (c : R → Bool) : ℝ := 𝔼 r, hit c r

def priced (M : ℝ) (s : ℝ) (c : R → Bool) (r : R) : ℝ :=
  hit c r * (s / max 1 (M * prob c))

theorem priced_abs (M s : ℝ) (c : R → Bool) (r : R) :
    |priced M s c r| ≤ |s| := by
  rw [priced, hit]
  split
  · rw [one_mul, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (M * prob c)))]
    exact div_le_self (abs_nonneg _) (le_max_left _ _)
  · rw [zero_mul, abs_zero]
    exact abs_nonneg _

theorem priced_mean (M s : ℝ) (c : R → Bool) :
    min 1 (M * prob c) * s = M * 𝔼 r, priced M s c r := by
  simp only [priced, ← expect_mul]
  rw [← prob]
  rcases le_total (M * prob c) 1 with h | h
  · rw [min_eq_right h, max_eq_left h, div_one, mul_assoc]
  · rw [min_eq_left h, max_eq_right h, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt
      (lt_of_lt_of_le zero_lt_one h)), one_mul]

def masked (M : ℝ) (s : F → Y → A → ℝ) (c : F → Y → A → R → Bool)
    (r : R) (f : F) (y : Y) : ℝ :=
  𝔼 a, priced M (s f y a) (c f y a) r

def covered (M : ℝ) (s : F → Y → A → ℝ) (c : F → Y → A → R → Bool)
    (f : F) (y : Y) : ℝ :=
  𝔼 a, min 1 (M * prob (c f y a)) * s f y a

omit [Fintype F] in
theorem covered_mean (M : ℝ) (s : F → Y → A → ℝ) (c : F → Y → A → R → Bool)
    (f : F) (w : Y → ℝ) :
    (𝔼 y, w y * covered M s c f y) = M * 𝔼 r, 𝔼 y, w y * masked M s c r f y := by
  rw [expect_comm univ univ (fun r y => w y * masked M s c r f y), mul_expect]
  refine expect_congr rfl fun y _ => ?_
  rw [← mul_expect, mul_left_comm M]
  unfold masked
  rw [expect_comm]
  simp only [covered, priced_mean, mul_expect]

theorem covered_bound [Nonempty R] (M : ℝ) (s : F → Y → A → ℝ)
    (c : F → Y → A → R → Bool) (w : Y → ℝ) (hw : ∀ y, |w y| ≤ 1) :
    (𝔼 f, (𝔼 y, w y * covered M s c f y)^2)
      ≤ M^2 * 𝔼 r, joint (masked M s c r) := by
  simp_rw [covered_mean, mul_pow, ← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
  refine (expect_le_expect fun f _ => mean_sq (fun r => 𝔼 y, w y * masked M s c r f y)).trans ?_
  rw [expect_comm]
  exact expect_le_expect fun r _ => joint_bound _ _ hw

#print axioms joint_bound
#print axioms priced_abs
#print axioms priced_mean
#print axioms covered_mean
#print axioms covered_bound

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Cover
end
