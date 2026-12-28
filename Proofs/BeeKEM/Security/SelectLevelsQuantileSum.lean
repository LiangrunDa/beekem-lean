module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Function

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

def exchange (i : I) : ((I → α) × α) ≃ ((I → α) × α) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem resample (i : I) (f : (I → α) → ℝ) :
    ∑ u, ∑ v, f (update u i v) = (Fintype.card α : ℝ) * ∑ u, f u := by
  have eq := (exchange (α := α) i).sum_comp (fun p ↦ f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simpa only [exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using eq

variable [Nonempty α]

theorem step (i : I) (f g : (I → α) → ℝ)
    (nonneg : ∀ u, 0 ≤ g u)
    (fixed : ∀ u v, g (update u i v) = g u)
    (mean : ∀ u, ∑ v, f (update u i v) ≤ (Fintype.card α : ℝ)) :
    ∑ u, f u * g u ≤ ∑ u, g u := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card α by positivity)
  rw [← resample i (fun u ↦ f u * g u),mul_sum]
  apply sum_le_sum
  intro u _
  simp only [fixed,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mean u) (nonneg u)

theorem triangular (rank : I → Nat) (T : Finset I) (g : I → (I → α) → ℝ)
    (nonneg : ∀ i ∈ T, ∀ u, 0 ≤ g i u)
    (fixed : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rank i ≤ rank j →
      ∀ u v, g i (update u j v) = g i u)
    (mean : ∀ i ∈ T, ∀ u, ∑ v, g i (update u i v) ≤ (Fintype.card α : ℝ)) :
    ∑ u, ∏ i ∈ T, g i u ≤ (Fintype.card (I → α) : ℝ) := by
  induction T using Finset.induction_on_max_value rank with
  | empty => simp
  | insert i T no high ih =>
    have sub := subset_insert i T
    have pos := fun a ha ↦ nonneg a (sub ha)
    have one := fun a ha ↦ mean a (sub ha)
    have rest := ih pos (fun a ha b hb ↦ fixed a (sub ha) b (sub hb)) one
    simp only [prod_insert no]
    refine (step i (g i) (fun u ↦ ∏ a ∈ T, g a u)
      (fun u ↦ prod_nonneg fun a ha ↦ pos a ha u) ?_ (mean i (mem_insert_self ..))).trans rest
    intro u v
    exact prod_congr rfl fun a ha ↦ fixed a (sub ha) i (mem_insert_self ..)
      (fun e ↦ no (e ▸ ha)) (high a ha) u v

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals.Average
