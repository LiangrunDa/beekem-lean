import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Transport

open Finset

theorem detail_bound {Ω : Type} [Fintype Ω] (i : ℕ) (p f g x : Ω → ℝ)
    (hp : ∀ t, 0 ≤ p t)
    (hf : ∑ t, p t * (f t - x t)^2 ≤ (1/4 : ℝ)^(i+1))
    (hg : ∑ t, p t * (g t - x t)^2 ≤ (1/4 : ℝ)^i) :
    ∑ t, p t * (f t - g t)^2 ≤ 9 * (1/4 : ℝ)^(i+1) := by
  calc
    _ ≤ ∑ t, p t * (3 * (f t - x t)^2 + 3/2 * (g t - x t)^2) := by
      refine sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hp t)
      nlinarith [sq_nonneg (2*(f t - x t) + (g t - x t))]
    _ = 3 * (∑ t, p t * (f t - x t)^2) + 3/2 * ∑ t, p t * (g t - x t)^2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      rw [pow_succ] at hf ⊢
      linarith

noncomputable def noise (m : ℕ) : ℝ :=
  ∑ i ∈ range m, 9 * (1/4 : ℝ)^(i+1) * (1/8 : ℝ)^(m-i)

theorem noise_le (m : ℕ) : noise m ≤ (9/4 : ℝ) * (1/4 : ℝ)^m := by
  induction m with
  | zero => simp [noise]; positivity
  | succ m ih =>
    have step : noise (m+1) = noise m * (1/8) + 9 * (1/4 : ℝ)^(m+1) * (1/8) := by
      unfold noise
      rw [sum_range_succ, sum_mul]
      congr 1
      · apply sum_congr rfl
        intro i hi
        have h : i < m := mem_range.mp hi
        rw [show m+1-i = m-i+1 by omega, pow_succ (1/8 : ℝ)]
        ring
      · rw [show m+1-m = 1 by omega, pow_one]
    rw [step, pow_succ]
    linarith

theorem mse_step (n : ℕ) (bias : ℝ) (var : ℕ → ℝ)
    (hb : bias^2 ≤ (1/4 : ℝ)^(n+1))
    (hv : ∀ i < n+1, var i ≤ 9 * (1/4 : ℝ)^(i+1) * (1/8 : ℝ)^(n+1-i)) :
    bias^2 + ∑ i ∈ range (n+1), var i ≤ (13/16 : ℝ) * (1/4 : ℝ)^n := by
  have hi : (∑ i ∈ range (n+1), var i) ≤ noise (n+1) :=
    sum_le_sum fun i h ↦ hv i (mem_range.mp h)
  have hn := noise_le (n+1)
  rw [pow_succ (1/4 : ℝ)] at hn hb
  linarith

private theorem work_sum (m : ℕ) :
    (∑ i ∈ range m, (8 : ℕ)^(m-i) * 16^i) ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, show m+1-m = 1 by omega, pow_one, pow_succ]
    have step : (∑ i ∈ range m, (8 : ℕ)^(m+1-i) * 16^i) =
        8 * ∑ i ∈ range m, (8 : ℕ)^(m-i) * 16^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [show m+1-i = m-i+1 by omega, pow_succ' 8, mul_assoc]
    rw [step]
    omega

def draws : ℕ → ℕ → ℕ
  | 0, n => 4^n
  | h+1, n =>
    max (4^n) (∑ i ∈ range (n+1), 8^(n+1-i) * (1 + draws h (i+1) + draws h i))

theorem draws_le (h n : ℕ) : draws h n ≤ 288^h * 16^n := by
  have leaf : (4 : ℕ)^n ≤ 16^n := Nat.pow_le_pow_left (by decide) n
  induction h generalizing n with
  | zero => simpa [draws] using leaf
  | succ h ih =>
    rw [draws]
    apply max_le
    · exact leaf.trans (Nat.le_mul_of_pos_left _ (by positivity))
    calc
      _ ≤ (18 * 288^h) * ∑ i ∈ range (n+1), 8^(n+1-i) * 16^i := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [show (18 : ℕ)*288^h * (8^(n+1-i)*16^i) =
            8^(n+1-i) * (18*(288^h*16^i)) by ring]
        apply Nat.mul_le_mul_left
        have h₁ := ih (i+1) (Nat.pow_le_pow_left (by decide) _)
        have h₂ := ih i (Nat.pow_le_pow_left (by decide) _)
        have h₃ : 0 < (288 : ℕ)^h * 16^i := by positivity
        rw [pow_succ, ← mul_assoc] at h₁
        omega
      _ ≤ (18 * 288^h) * 16^(n+1) := Nat.mul_le_mul_left _ (work_sum _)
      _ = _ := by rw [pow_succ, pow_succ]; ring

theorem sign_regret (x estimate : ℝ) :
    |x| - (if 0 ≤ estimate then 1 else -1) * x ≤ 2 * |estimate - x| := by
  have h₁ := le_abs_self (estimate - x)
  have h₂ := neg_le_abs (estimate - x)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    split <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hx)]
    split <;> linarith

#print axioms detail_bound
#print axioms mse_step
#print axioms draws_le
#print axioms sign_regret

end BeeKEM.Research.Transport
