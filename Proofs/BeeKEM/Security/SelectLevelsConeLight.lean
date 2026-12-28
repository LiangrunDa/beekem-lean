module

public import Proofs.BeeKEM.Security.SelectLevelsConeHeavy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} {B : Nat} {μ : Weights X} {f : X → I}

theorem light_le (μ : Weights X) (f : X → I) (B : Nat) (S : Finset I) :
    (B : ℝ≥0∞) * μ.value (fun x ↦ f x ∈ S ∧ ¬ Heavy μ f B (f x)) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i S no ih =>
    rw [μ.split _ (fun x ↦ f x = i),mul_add,card_insert_of_notMem no,Nat.cast_add,
      Nat.cast_one,add_comm (S.card : ℝ≥0∞)]
    refine add_le_add ?_ ((mul_le_mul_right (μ.mono ?_) _).trans ih)
    · by_cases yes : Heavy μ f B i
      · have zero : (fun x ↦ (f x ∈ insert i S ∧ ¬ Heavy μ f B (f x)) ∧ f x = i) =
            fun _ ↦ False := by
          funext x
          exact propext (iff_false_intro fun h ↦ h.1.2 (h.2.symm ▸ yes))
        rw [zero,μ.empty,mul_zero]
        exact zero_le_one
      exact (mul_le_mul_right (μ.mono fun _ h ↦ h.2) _).trans (le_of_not_gt yes)
    exact fun _ h ↦ ⟨(mem_insert.mp h.1.1).resolve_left h.2,h.1.2⟩

theorem normalized {A : Nat} {S : Finset I} (le : A * S.card ≤ B) (pos : 0 < B) :
    (A : ℝ≥0∞) * μ.value (fun x ↦ f x ∈ S ∧ ¬ Heavy μ f B (f x)) ≤ 1 := by
  apply (ENNReal.mul_le_mul_iff_right (by exact_mod_cast pos.ne' : (B : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top B)).mp
  rw [mul_left_comm,mul_one]
  exact (mul_le_mul_right (light_le μ f B S) _).trans (by exact_mod_cast le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
