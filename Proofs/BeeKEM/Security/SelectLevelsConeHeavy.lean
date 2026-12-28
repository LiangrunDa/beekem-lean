module

public import Proofs.BeeKEM.Security.SelectLevelsConeSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} {B : Nat} {μ : Weights X} {f : X → I}

def Heavy (μ : Weights X) (f : X → I) (B : Nat) (i : I) : Prop :=
  1 < (B : ℝ≥0∞) * μ.value (fun x ↦ f x = i)

theorem heavy_le (S : Finset I) (all : ∀ i ∈ S, Heavy μ f B i) :
    (S.card : ℝ≥0∞) ≤ B * μ.value (fun x ↦ f x ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S no ih =>
    have one := all i (mem_insert_self ..)
    have rest := ih fun j hj ↦ all j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem no,Nat.cast_add,Nat.cast_one,
      μ.split _ (fun x ↦ f x = i),mul_add,add_comm (S.card : ℝ≥0∞)]
    refine add_le_add (one.le.trans (mul_le_mul_right (μ.mono ?_) _))
      (rest.trans (mul_le_mul_right (μ.mono ?_) _))
    · exact fun _ h ↦ ⟨mem_insert.mpr (.inl h),h⟩
    exact fun _ h ↦ ⟨mem_insert_of_mem h,fun eq ↦ no (eq ▸ h)⟩

theorem heavy_card (S : Finset I) (all : ∀ i ∈ S, Heavy μ f B i) : S.card ≤ 2*B := by
  have bound := (heavy_le S all).trans (mul_le_mul_right (μ.bound _) _)
  rw [mul_comm] at bound
  exact_mod_cast bound

theorem heavy_set (μ : Weights X) (f : X → I) (B : Nat) :
    ∃ S : Finset I, S.card ≤ 2*B ∧ ∀ i, i ∈ S ↔ Heavy μ f B i := by
  classical
  let p : Set I := {i | Heavy μ f B i}
  have finite : p.Finite := by
    by_contra no
    obtain ⟨S,sub,size⟩ := Set.Infinite.exists_subset_card_eq no (2*B+1)
    have bound := heavy_card (f := f) (μ := μ) (B := B) S fun _ h ↦ sub h
    omega
  exact ⟨finite.toFinset,heavy_card _ fun _ h ↦ finite.mem_toFinset.mp h,
    fun _ ↦ finite.mem_toFinset⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
