import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Transport.TriangularFour

open Finset

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def mixed (X Y : I → J → ℝ) : ℝ := ∑ i, ∑ k, (∑ j, X i j * Y k j)^2

theorem mixed_comm (X Y : I → J → ℝ) : mixed X Y = mixed Y X := by
  unfold mixed
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  simp only [mul_comm]

private theorem exchange (f : I → I → J → J → ℝ) :
    (∑ i, ∑ k, ∑ j, ∑ l, f i k j l) = ∑ j, ∑ l, ∑ i, ∑ k, f i k j l := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f i k j l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, f i k j l := sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, f i k j l :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem mixed_gram (X Y : I → J → ℝ) :
    mixed X Y = ∑ j, ∑ l, (∑ i, X i j * X i l) * (∑ k, Y k j * Y k l) := by
  simp only [mixed, sq, Fintype.sum_mul_sum]
  rw [exchange]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_le (X Y : I → J → ℝ) :
    4 * mixed Y X ≤ mixed Y Y + 4 * mixed X X := by
  rw [mixed_gram, mixed_gram, mixed_gram]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  nlinarith [sq_nonneg ((∑ i, Y i j * Y i l) - 2 * (∑ i, X i j * X i l))]

def Nested (A : I → J → Prop) : Prop :=
  ∀ i k, (∀ j, A i j → A k j) ∨ (∀ j, A k j → A i j)

def keep (A : I → J → Prop) [∀ i j, Decidable (A i j)] (X : I → J → ℝ) : I → J → ℝ :=
  fun i j => if A i j then X i j else 0

theorem cut_le (X : I → J → ℝ) (A : I → J → Prop) [∀ i j, Decidable (A i j)]
    (h : Nested A) :
    mixed (keep A X) (keep A X) ≤ 4 * mixed X X := by
  let Y := keep A X
  have h₁ : mixed Y Y ≤ mixed Y X + mixed X Y := by
    unfold mixed
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rcases h i k with hrow | hrow
    · have he : (∑ j, Y i j * Y k j) = ∑ j, Y i j * X k j := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : A i j
        · simp only [Y, keep, ite_eq_left hj, ite_eq_left (hrow j hj)]
        · simp only [Y, keep, ite_eq_right hj, zero_mul]
      rw [he]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have he : (∑ j, Y i j * Y k j) = ∑ j, X i j * Y k j := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : A k j
        · simp only [Y, keep, ite_eq_left hj, ite_eq_left (hrow j hj)]
        · simp only [Y, keep, ite_eq_right hj, mul_zero]
      rw [he]
      exact le_add_of_nonneg_left (sq_nonneg _)
  rw [mixed_comm X Y] at h₁
  change mixed Y Y ≤ 4 * mixed X X
  linarith only [h₁, gram_le X Y]

end

end BeeKEM.Research.Transport.TriangularFour
