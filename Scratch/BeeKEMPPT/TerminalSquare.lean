import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace BeeKEM.TerminalSquare

noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

def out (a b z : Bool) : Bool :=
  if a == b then false else if a then z else !z

theorem diff (a b x y : Bool) :
    bit (out a b x) - bit (out a b y) =
      (bit a - bit b) * (bit x - bit y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp [out, bit]

variable {X H : Type} [Fintype X] [Fintype H]

def gap (f g : X → Bool) : ℝ := 𝔼 x, (bit (f x) - bit (g x))

def trial (f g : X → Bool) : ℝ :=
  𝔼 x, 𝔼 y, (bit (out (f x) (g x) (f y)) - bit (out (f x) (g x) (g y)))

theorem square (f g : X → Bool) : trial f g = gap f g ^ 2 := by
  simp only [trial, diff, gap, sq, Fintype.expect_mul_expect]

theorem terminal_bound (f g : H → X → Bool) (w : H → ℝ) (hw : ∀ h, 0 ≤ w h)
    (s : Finset H) {n : ℝ} (mass : ∑ h ∈ s, w h ≤ n) :
    |∑ h ∈ s, w h * gap (f h) (g h)| ^ 2 ≤
      n * ∑ h, w h * trial (f h) (g h) := by
  have hn : 0 ≤ n := (sum_nonneg (s := s) (fun h _ => hw h)).trans mass
  have pos : ∀ h : H, 0 ≤ w h * gap (f h) (g h) ^ 2 :=
    fun h => mul_nonneg (hw h) (sq_nonneg _)
  simp only [square, sq_abs]
  apply le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun h _ => hw h) (fun h _ => pos h) (fun h _ => le_of_eq (by ring)))
  exact mul_le_mul mass
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun h _ _ => pos h))
    (sum_nonneg (fun h _ => pos h)) hn

end

end BeeKEM.TerminalSquare
