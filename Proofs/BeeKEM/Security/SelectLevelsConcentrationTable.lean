module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

def miss {N : Nat} (p : X → Prop) (hit : I → X → Prop) (C : Fin N → I) : X → Prop :=
  fun x ↦ p x ∧ ∀ j, ¬hit (C j) x

theorem Frequent.directory [Nonempty I] (all : Frequent μ p hit A B) :
    ∃ C : Fin (2*B+1) → I, (A : ℝ≥0∞) * μ.value (miss p hit C) ≤ 1 := by
  obtain ⟨S,size,cost⟩ := all.cover
  obtain ⟨C,ok⟩ := PartialCover.enumerate S size
  refine ⟨C,(mul_le_mul_right (μ.mono ?_) _).trans cost⟩
  intro x hx
  refine ⟨hx.1,fun i mem yes ↦ ?_⟩
  obtain ⟨j,rfl⟩ := ok i mem
  exact hx.2 j yes

theorem Weights.directory_le {N : Nat} (μ : Weights X) (hit : I → X → Prop)
    (p : X → Prop) (C : Fin N → I) {e : ℝ≥0∞}
    (each : ∀ i, μ.value (fun x ↦ p x ∧ hit i x) ≤ e) :
    μ.value p ≤ μ.value (miss p hit C) + N * e := by
  have sub : μ.value p ≤ μ.value (left p (fun j ↦ hit (C j)) univ) +
      ∑ j, μ.value (fun x ↦ p x ∧ hit (C j) x) := μ.left_le ..
  refine sub.trans (add_le_add (μ.mono ?_) ?_)
  · exact fun x hx ↦ ⟨hx.1,fun j ↦ hx.2 j (mem_univ _)⟩
  calc
    _ ≤ ∑ _j : Fin N, e := sum_le_sum fun j _ ↦ each (C j)
    _ = _ := by simp [nsmul_eq_mul]

theorem Weights.best [Nonempty I] [Fintype I] (μ : Weights X)
    (p : X → Prop) (hit : I → X → Prop) :
    ∃ i, ∀ j, μ.value (fun x ↦ p x ∧ hit j x) ≤ μ.value (fun x ↦ p x ∧ hit i x) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image
    (fun j ↦ μ.value (fun x ↦ p x ∧ hit j x)) univ_nonempty
  exact ⟨i,fun j ↦ hi j (mem_univ _)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
