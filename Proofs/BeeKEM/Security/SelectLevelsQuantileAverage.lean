module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Function

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

section
variable {X : Type} [Fintype X] [Nonempty X] {D : Finset X} {B : Nat}

theorem positive (ok : Fintype.card X ≤ B * D.card) : 0 < D.card := by
  by_contra! no
  have := Fintype.card_pos (α := X)
  rw [Nat.eq_zero_of_le_zero no,mul_zero] at ok
  exact this.not_ge ok

theorem tangent (x c : ℝ) : Real.exp c * (x - c + 1) ≤ Real.exp x := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-c))
    (Real.exp_pos c).le).trans ?_
  rw [← Real.exp_add,show c + (x - c) = x by ring]

theorem exponential (ok : Fintype.card X ≤ B * D.card) (f g : X → ℝ) (c : ℝ)
    (nonneg : ∀ u, 0 ≤ g u) (total : ∑ u, g u ≤ (Fintype.card X : ℝ))
    (dom : ∀ u ∈ D, Real.exp (f u) ≤ g u)
    (avg : (D.card : ℝ) * c ≤ ∑ u ∈ D, f u) : Real.exp c ≤ B := by
  have pos := positive ok
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < D.card by positivity)
  calc
    _ ≤ Real.exp c * ∑ u ∈ D, (f u - c + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos c).le
      rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      linarith
    _ = ∑ u ∈ D, Real.exp c * (f u - c + 1) := mul_sum ..
    _ ≤ ∑ u ∈ D, g u := sum_le_sum fun u hu ↦ (tangent _ _).trans (dom u hu)
    _ ≤ ∑ u, g u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦ nonneg u
    _ ≤ Fintype.card X := total
    _ ≤ _ := by exact_mod_cast ok
end

variable [Nonempty α] {D : Finset (I → α)} {B : Nat}

theorem bound (rank : I → Nat) (T : Finset I) (ok : Fintype.card (I → α) ≤ B * D.card)
    (f g : I → (I → α) → ℝ) (c : I → ℝ)
    (nonneg : ∀ i ∈ T, ∀ u, 0 ≤ g i u)
    (fixed : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rank i ≤ rank j →
      ∀ u v, g i (update u j v) = g i u)
    (mean : ∀ i ∈ T, ∀ u, ∑ v, g i (update u i v) ≤ (Fintype.card α : ℝ))
    (dom : ∀ i ∈ T, ∀ u ∈ D, Real.exp (f i u) ≤ g i u)
    (avg : ∀ i ∈ T, (D.card : ℝ) * c i ≤ ∑ u ∈ D, f i u) :
    Real.exp (∑ i ∈ T, c i) ≤ B := by
  refine exponential ok (fun u ↦ ∑ i ∈ T, f i u) (fun u ↦ ∏ i ∈ T, g i u) _
    (fun u ↦ prod_nonneg fun i hi ↦ nonneg i hi u) (triangular rank T g nonneg fixed mean) ?_ ?_
  · intro u hu
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun i hi ↦ dom i hi u hu)
  rw [mul_sum,sum_comm (s := D)]
  exact sum_le_sum avg

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average
