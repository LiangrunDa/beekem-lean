module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

theorem Frequent.steps (all : Frequent μ p hit A B) (n : Nat) :
    ∃ S : Finset I, S.card ≤ n ∧
      ((A : ℝ≥0∞) * μ.value (left p hit S) ≤ 1 ∨
        (n : ℝ≥0∞) + B * μ.value (left p hit S) ≤ B * μ.value p) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,le_rfl,.inr ?_⟩
    rw [Nat.cast_zero,zero_add]
    exact mul_le_mul_right (μ.mono fun _ h ↦ h.1) _
  | succ n ih =>
    obtain ⟨S,num,progress⟩ := ih
    let r := left p hit S
    by_cases stop : (A : ℝ≥0∞) * μ.value r ≤ 1
    · exact ⟨S,Nat.le_succ_of_le num,.inl stop⟩
    obtain ⟨i,big⟩ := all r (fun _ h ↦ h.1) (lt_of_not_ge stop)
    have eq : left p hit (insert i S) = fun x ↦ r x ∧ ¬hit i x := by
      funext x
      apply propext
      simp only [r,left,forall_mem_insert]
      tauto
    refine ⟨insert i S,(card_insert_le ..).trans (Nat.succ_le_succ num),.inr ?_⟩
    rw [eq,Nat.cast_succ,add_assoc]
    apply le_trans _ (progress.resolve_left stop)
    apply add_le_add le_rfl
    rw [μ.split (left p hit S) (hit i),mul_add]
    exact add_le_add big.le le_rfl

theorem Frequent.cover (all : Frequent μ p hit A B) :
    ∃ S : Finset I, S.card ≤ 2*B+1 ∧ (A : ℝ≥0∞) * μ.value (left p hit S) ≤ 1 := by
  obtain ⟨S,size,yes⟩ := all.steps (2*B+1)
  refine ⟨S,size,yes.resolve_right fun bad ↦ ?_⟩
  have le := (le_self_add.trans bad).trans
    (mul_le_mul_right (μ.bound p) (B : ℝ≥0∞))
  have : 2*B+1 ≤ B*2 := by exact_mod_cast le
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
