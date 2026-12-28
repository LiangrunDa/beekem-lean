import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Proofs.BeeKEM.TerminalJoint

open Finset

variable {I : Type}

theorem match_pair (s : Finset I) (p x y : I → ℝ) (mass : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ((x i - x j) * (y i - y j) / 2)) =
      (∑ i ∈ s, p i * (x i * y i)) -
        (∑ i ∈ s, p i * x i) * (∑ i ∈ s, p i * y i) := by
  have row (i : I) :
      (∑ j ∈ s, p i * p j * ((x i - x j) * (y i - y j) / 2)) =
        (p i * (x i * y i)) * (∑ j ∈ s, p j) / 2 -
        (p i * x i) * (∑ j ∈ s, p j * y j) / 2 -
        (p i * y i) * (∑ j ∈ s, p j * x j) / 2 +
        p i * (∑ j ∈ s, p j * (x j * y j)) / 2 := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [row]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, div_eq_mul_inv,
    ← Finset.sum_mul, mass]
  ring

theorem tail (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    (↑n+1) * p * (1-p)^n ≤ 1 - (1-p)^(n+1) := by
  have le : 0 ≤ 1-p := sub_nonneg.mpr hi
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : (1-p)^(n+1) ≤ 1 := pow_le_one₀ le (sub_le_self 1 lo)
      have h₁ := mul_le_mul_of_nonneg_left ih le
      have h₂ := mul_le_mul_of_nonneg_left hp lo
      push_cast
      rw [pow_succ, pow_succ, pow_succ]
      rw [pow_succ] at h₁ h₂
      linarith only [h₁, h₂]

theorem triple (p v : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (bound : v^2 ≤ 1) (n : ℕ) :
    (↑n+1) * (p*v^2 - p*v^2*(1-(1-p)^n)^3) ≤ 3 := by
  let q := (1-p)^n
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hi) _
  have hq' : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hi) (sub_le_self 1 lo)
  have hbad : 1-(1-q)^3 ≤ 3*q := by
    linarith only [mul_nonneg (sq_nonneg q) (show 0 ≤ 3-q by linarith)]
  have hn : 0 ≤ (↑n+1:ℝ) := by positivity
  have hx : (↑n+1)*p*q ≤ 1 := (tail p lo hi n).trans
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hi) _))
  calc
    _ = (↑n+1)*p*v^2*(1-(1-q)^3) := by unfold q; ring
    _ ≤ (↑n+1)*p*v^2*(3*q) :=
      mul_le_mul_of_nonneg_left hbad (by positivity)
    _ = 3*((↑n+1)*p*q)*v^2 := by ring
    _ ≤ 3*((↑n+1)*p*q) := mul_le_of_le_one_right (by positivity) bound
    _ ≤ 3 := by linarith

theorem first (s : Finset I) (level : I → ℕ) (mass : I → ℕ → ℝ)
    (err : I → ℕ → ℝ) (step : ∀ i ∈ s, ∀ t < level i,
      |mass i t - mass i (t+1)| ≤ err i t) :
    |(∑ i ∈ s, mass i 0) - ∑ i ∈ s, mass i (level i)| ≤
      ∑ i ∈ s, ∑ t ∈ range (level i), err i t := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [abs_sub_comm, ← sum_range_sub (mass i) (level i)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht ↦ ?_)
  rw [abs_sub_comm]
  exact step i hi t (mem_range.mp ht)

end Proofs.BeeKEM.TerminalJoint
