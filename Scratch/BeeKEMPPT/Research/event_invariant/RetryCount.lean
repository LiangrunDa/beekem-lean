import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace BeeKEM.Retry

open Finset

private def budget (T : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  1 + 2 * (2 ^ ℓ - 1) + ∑ d ∈ Ico 1 ℓ, 2 * (2 ^ (ℓ - d) - 1) * T d

private theorem weight_succ (n : ℕ) :
    2 * (2 ^ (n + 1) - 1) = 2 * (2 * (2 ^ n - 1)) + 2 := by
  have h : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

private theorem budget_succ (T : ℕ → ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    budget T (ℓ + 1) = 2 * budget T ℓ + 1 + 2 * ∑ d ∈ Ico 1 (ℓ + 1), T d := by
  have step : (∑ d ∈ Ico 1 (ℓ + 1), 2 * (2 ^ (ℓ + 1 - d) - 1) * T d) =
      2 * (∑ d ∈ Ico 1 ℓ, 2 * (2 ^ (ℓ - d) - 1) * T d) +
      2 * ∑ d ∈ Ico 1 (ℓ + 1), T d := by
    have zero : (∑ d ∈ Ico 1 (ℓ + 1), 2 * (2 ^ (ℓ - d) - 1) * T d) =
        (∑ d ∈ Ico 1 ℓ, 2 * (2 ^ (ℓ - d) - 1) * T d) := by
      rw [sum_Ico_succ_top hℓ]
      simp
    rw [← zero, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    have le : d ≤ ℓ := Nat.le_of_lt_succ (mem_Ico.mp hd).2
    rw [show ℓ + 1 - d = ℓ - d + 1 by omega, weight_succ, add_mul, mul_assoc]
  unfold budget
  rw [step, weight_succ]
  omega

theorem branch_bound (T : ℕ → ℕ)
    (h : ∀ ℓ, 1 ≤ ℓ →
      T ℓ ≤ 1 + 2 * (2 ^ ℓ - 1) + ∑ d ∈ Finset.Ico 1 ℓ, 2 * (2 ^ (ℓ - d) - 1) * T d) :
    ∀ ℓ, 1 ≤ ℓ → T ℓ ≤ 5 ^ ℓ := by
  intro ℓ hℓ
  have aux : budget T ℓ ≤ 5 ^ ℓ ∧ 1 + 2 * (∑ d ∈ Ico 1 ℓ, T d) ≤ 5 ^ ℓ := by
    induction ℓ, hℓ using Nat.le_induction with
    | base => simp [budget]
    | succ n hn ih =>
      have bound : T n ≤ budget T n := h n hn
      rw [budget_succ T n hn, sum_Ico_succ_top hn, pow_succ]
      omega
  exact (h ℓ hℓ).trans aux.1

end BeeKEM.Retry

#print axioms BeeKEM.Retry.branch_bound
