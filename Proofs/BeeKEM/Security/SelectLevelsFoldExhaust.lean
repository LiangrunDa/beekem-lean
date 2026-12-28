module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

namespace Weights

variable (μ : Weights X) (p : X → Prop) (hit : I → X → Prop) (B : Nat)

theorem exhaust_steps (n : Nat) :
    ∃ S : Finset I, S.card ≤ n ∧
      ((∀ i, (B : ℝ≥0∞) * μ.value (fun x ↦ left p hit S x ∧ hit i x) ≤ 1) ∨
        (n : ℝ≥0∞) + B * μ.value (left p hit S) ≤ B * μ.value p) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,le_rfl,.inr ?_⟩
    rw [Nat.cast_zero,zero_add]
    exact mul_le_mul_right (μ.mono fun _ h ↦ h.1) _
  | succ n ih =>
    obtain ⟨S,num,progress⟩ := ih
    rcases progress with done | step
    · exact ⟨S,Nat.le_succ_of_le num,.inl done⟩
    by_cases stop : ∀ i, (B : ℝ≥0∞) * μ.value (fun x ↦ left p hit S x ∧ hit i x) ≤ 1
    · exact ⟨S,Nat.le_succ_of_le num,.inl stop⟩
    obtain ⟨i,big⟩ := not_forall.mp stop
    have eq : left p hit (insert i S) = fun x ↦ left p hit S x ∧ ¬hit i x := by
      funext x
      apply propext
      simp only [left,forall_mem_insert]
      tauto
    refine ⟨insert i S,(card_insert_le ..).trans (Nat.succ_le_succ num),.inr ?_⟩
    rw [eq,Nat.cast_succ,add_assoc]
    apply le_trans _ step
    apply add_le_add le_rfl
    rw [μ.split (left p hit S) (hit i),mul_add]
    exact add_le_add (le_of_not_ge big) le_rfl

theorem exhaust [Nonempty I] :
    ∃ C : Fin (2*B+1) → I, ∀ i,
      (B : ℝ≥0∞) * μ.value (fun x ↦ miss p hit C x ∧ hit i x) ≤ 1 := by
  obtain ⟨S,num,progress⟩ := μ.exhaust_steps p hit B (2*B+1)
  have ok := progress.resolve_right fun bad ↦ by
    have le := (le_self_add.trans bad).trans (mul_le_mul_right (μ.bound p) (B : ℝ≥0∞))
    have : 2*B+1 ≤ B*2 := by exact_mod_cast le
    omega
  obtain ⟨C,all⟩ := PartialCover.enumerate S num
  refine ⟨C,fun i ↦ (mul_le_mul_right (μ.mono ?_) _).trans (ok i)⟩
  rintro x ⟨⟨yes,no⟩,used⟩
  refine ⟨⟨yes,fun c mem found ↦ ?_⟩,used⟩
  obtain ⟨j,rfl⟩ := all c mem
  exact no j found

end Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
