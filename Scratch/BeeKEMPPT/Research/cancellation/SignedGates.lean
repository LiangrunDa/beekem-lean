import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.SignedGates

noncomputable section

def least (a b c d : ℝ) : ℝ := min (min a b) (min c d)

def best (a b c d : ℝ) : ℝ :=
  let s := a + b + c + d
  max (max |s - 2*a| |s - 2*b|) (max |s - 2*c| |s - 2*d|)

private theorem least_mem (a b c d : ℝ) :
    least a b c d = a ∨ least a b c d = b ∨
    least a b c d = c ∨ least a b c d = d := by
  grind [least]

private theorem best_lower (a b c d : ℝ) :
    a + b + c + d - 2 * least a b c d ≤ best a b c d := by
  rcases least_mem a b c d with h | h | h | h <;> rw [h] <;> unfold best <;> dsimp only
  · exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem best_upper (a b c d : ℝ) (h : 0 ≤ least a b c d) :
    best a b c d ≤ a + b + c + d - 2 * least a b c d := by
  have ha : least a b c d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb : least a b c d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hc : least a b c d ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hd : least a b c d ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  simp only [best, max_le_iff, abs_le]
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
         ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private theorem signed_gain (a b c d : ℝ) :
    max 0 (a + b + c + d - best a b c d) = 2 * max 0 (least a b c d) := by
  have lo := best_lower a b c d
  rcases le_total 0 (least a b c d) with h | h
  · rw [max_eq_right h, le_antisymm (best_upper a b c d h) lo]
    rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith), mul_zero]

private theorem best_neg (a b c d : ℝ) :
    best (-a) (-b) (-c) (-d) = best a b c d := by
  have flip (x : ℝ) :
      |-a + -b + -c + -d - 2*(-x)| = |a + b + c + d - 2*x| := by
    rw [show -a + -b + -c + -d - 2*(-x) = -(a + b + c + d - 2*x) by ring, abs_neg]
  simp only [best, flip]

theorem four_gain (a b c d : ℝ) :
    max 0 (|a + b + c + d| - best a b c d) =
      2 * max (max 0 (least a b c d)) (max 0 (least (-a) (-b) (-c) (-d))) := by
  have hp := signed_gain a b c d
  have hn := signed_gain (-a) (-b) (-c) (-d)
  rw [best_neg, show -a + -b + -c + -d = -(a+b+c+d) by ring] at hn
  have hmul : (0 : ℝ) ≤ 2 := by linarith
  rw [mul_max_of_nonneg _ _ hmul, ← hp, ← hn, abs_eq_max_neg]
  grind

end

end BeeKEM.SignedGates
