module

public import Proofs.BeeKEM.Security.SelectLevelsPrecisionAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

structure Weights (X : Type) where
  value : (X → Prop) → ℝ≥0∞
  empty : value (fun _ ↦ False) = 0
  bound : ∀ p, value p ≤ 2
  mono : ∀ {p r : X → Prop}, (∀ x, p x → r x) → value p ≤ value r
  split : ∀ p r : X → Prop, value p = value (fun x ↦ p x ∧ r x) + value (fun x ↦ p x ∧ ¬r x)

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

theorem Weights.union_le (μ : Weights X) (p r : X → Prop) :
    μ.value (fun x ↦ p x ∨ r x) ≤ μ.value p + μ.value r := by
  rw [μ.split (fun x ↦ p x ∨ r x) p]
  exact add_le_add (μ.mono fun _ h ↦ h.2) (μ.mono fun _ h ↦ h.1.resolve_left h.2)

theorem Weights.exists_le (μ : Weights X) (f : I → X → Prop) (S : Finset I) :
    μ.value (fun x ↦ ∃ i ∈ S, f i x) ≤ ∑ i ∈ S, μ.value (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [μ.empty]
  | @insert i S no ih =>
    simp only [exists_mem_insert,sum_insert no]
    exact (μ.union_le _ _).trans (add_le_add le_rfl ih)

def left (p : X → Prop) (hit : I → X → Prop) (S : Finset I) : X → Prop :=
  fun x ↦ p x ∧ ∀ i ∈ S, ¬ hit i x

theorem Weights.left_le (μ : Weights X) (p : X → Prop) (hit : I → X → Prop) (S : Finset I) :
    μ.value p ≤ μ.value (left p hit S) + ∑ i ∈ S, μ.value (fun x ↦ p x ∧ hit i x) := by
  classical
  apply le_trans _ (add_le_add le_rfl (μ.exists_le (fun i x ↦ p x ∧ hit i x) S))
  refine (μ.mono ?_).trans (μ.union_le _ _)
  intro x hx
  by_cases yes : ∃ i ∈ S, hit i x
  · obtain ⟨i,mem,ok⟩ := yes
    exact .inr ⟨i,mem,hx,ok⟩
  exact .inl ⟨hx,fun i mem ok ↦ yes ⟨i,mem,ok⟩⟩

def Frequent (μ : Weights X) (p : X → Prop) (hit : I → X → Prop) (A B : Nat) :=
  ∀ r : X → Prop, (∀ x, r x → p x) → 1 < (A : ℝ≥0∞) * μ.value r →
    ∃ i, 1 < (B : ℝ≥0∞) * μ.value (fun x ↦ r x ∧ hit i x)

theorem Frequent.restrict (all : Frequent μ p hit A B) (sub : ∀ x, r x → p x) :
    Frequent μ r hit A B :=
  fun s le ↦ all s fun x hx ↦ sub x (le x hx)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
