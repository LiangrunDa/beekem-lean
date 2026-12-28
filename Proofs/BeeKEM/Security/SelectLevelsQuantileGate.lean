module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileFrequent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Function

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

variable [DecidableEq α] [Nonempty α] {B : Nat} {D : Finset (I → α)}

theorem gated (rank : I → Nat) (T : Finset I)
    (ok : Fintype.card (I → α) ≤ B * D.card)
    (Q : I → Finset (I → α)) (S : I → Finset α) (y : I → ℝ)
    (range : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ 1)
    (eq : ∀ i ∈ T, ((S i).card : ℝ) * (y i + 1) = Fintype.card α)
    (past : ∀ i ∈ T, ∀ j ∈ T, rank i ≤ rank j →
      ∀ u v, update u j v ∈ Q i ↔ u ∈ Q i)
    (force : ∀ i ∈ T, ∀ u ∈ D, u ∈ Q i → u i ∈ S i)
    (often : ∀ i ∈ T, D.card ≤ 8 * (D.filter fun u ↦ u ∈ Q i).card) :
    Real.exp ((∑ i ∈ T, y i) / 2) ≤ (B : ℝ)^8 := by
  let f (i : I) (u : I → α) := if u ∈ Q i then y i / 2 else 0
  let g (i : I) (u : I → α) :=
    if u ∈ Q i then (if u i ∈ S i then y i + 1 else 0) else 1
  have est : Real.exp (∑ i ∈ T, y i / 16) ≤ (B : ℝ) := by
    refine bound rank T ok f g (fun i ↦ y i / 16) ?_ ?_ ?_ ?_ ?_
    · intro i hi u
      have := (range i hi).1
      unfold g
      split_ifs <;> positivity
    · intro i hi j hj ne le u v
      simp only [g,past i hi j hj le,update_of_ne ne]
    · intro i hi u
      by_cases act : u ∈ Q i
      · simp only [g,past i hi i hi le_rfl,act,ite_true,update_self,← sum_filter,
          filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        exact (eq i hi).le
      simp [g,past i hi i hi le_rfl,act]
    · intro i hi u hu
      by_cases act : u ∈ Q i
      · simp only [f,g,act,force i hi u hu act,ite_true]
        exact Weight.exp_half_le (range i hi).1 (range i hi).2
      simp [f,g,act]
    intro i hi
    have aux : (D.card : ℝ) ≤ 8 * ((D.filter fun u ↦ u ∈ Q i).card : ℝ) := by
      exact_mod_cast often i hi
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right aux (range i hi).1]
  have cost := pow_le_pow_left₀ (Real.exp_pos _).le est 8
  rw [← sum_div,← Real.exp_natCast_mul,show (↑(8 : Nat)) *
    ((∑ i ∈ T, y i) / 16) = (∑ i ∈ T, y i) / 2 by ring] at cost
  exact cost

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average
