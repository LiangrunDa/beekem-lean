module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileTilt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Function

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

variable [DecidableEq α] [Nonempty α] {B : Nat} {D : Finset (I → α)}

theorem frequent (T : Finset I) (ok : Fintype.card (I → α) ≤ B * D.card)
    (S : I → Finset α) (d : I → Nat)
    (pos : ∀ i ∈ T, 0 < d i)
    (eq : ∀ i ∈ T, (S i).card * d i = Fintype.card α)
    (freq : ∀ i ∈ T, 7 * D.card ≤ 8 * (D.filter fun u ↦ u i ∈ S i).card) :
    ∏ i ∈ T, d i ≤ B^8 := by
  let f (i : I) (u : I → α) := tilt (d i) (S i) (u i)
  have est : Real.exp (∑ i ∈ T, Real.log (d i) / 8) ≤ (B : ℝ) := by
    refine bound (fun _ ↦ 0) T ok f (fun i u ↦ Real.exp (f i u))
      (fun i ↦ Real.log (d i) / 8) (fun _ _ _ ↦ (Real.exp_pos _).le) ?_ ?_
      (fun _ _ _ _ ↦ le_rfl) (fun i hi ↦ tilted_avg (D := D) (S := S i) (pos i hi) (fun u : I → α ↦ u i) (freq i hi))
    · intro i _ j _ ne _ u v
      simp only [f,update_of_ne ne]
    intro i hi u
    simp only [f,update_self]
    exact tilted_mean (pos i hi) (eq i hi)
  have cost := pow_le_pow_left₀ (Real.exp_pos _).le est 8
  rw [← sum_div,← Real.exp_natCast_mul,show (↑(8 : Nat)) *
    ((∑ i ∈ T, Real.log (d i)) / 8) = ∑ i ∈ T, Real.log (d i) by ring,Real.exp_sum] at cost
  have eqprod : ∏ i ∈ T, Real.exp (Real.log (d i)) = ∏ i ∈ T, (d i : ℝ) :=
    prod_congr rfl fun i hi ↦ Real.exp_log (by exact_mod_cast pos i hi)
  rw [eqprod] at cost
  exact_mod_cast cost

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average
