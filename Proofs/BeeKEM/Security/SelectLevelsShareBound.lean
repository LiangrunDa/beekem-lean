module

public import Proofs.BeeKEM.Security.SelectLevelsShareExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop)
    (p : X → Prop) (fallback : X → I)

variable (valid : ∀ x, p x → hit (fallback x) x)

def rare (B : Nat) (x : X) :=
  p x ∧ ¬ μ.Popular hit p fallback B (μ.assign hit p fallback x)

include valid

theorem rare_single (B : Nat) (i : I) :
    (B : ℝ≥0∞) * μ.value (fun x ↦ μ.rare hit p fallback B x ∧ hit i x) ≤ 1 := by
  have eq : μ.rare hit p fallback B = μ.rest hit p (μ.cutoff hit p B) :=
    funext fun x ↦ propext (μ.quiet_iff hit p fallback valid B x).symm
  rw [eq]
  exact μ.quiet hit p B i

theorem rare_directory (B : Nat) {N : Nat} (C : Fin N → I) :
    (B : ℝ≥0∞) * μ.value (fun x ↦ μ.rare hit p fallback B x ∧ ∃ j, hit (C j) x) ≤ N := by
  let r := μ.rare hit p fallback B
  calc
    _ ≤ (B : ℝ≥0∞) * μ.value (fun x ↦ ∃ j ∈ univ, r x ∧ hit (C j) x) := by
      refine mul_le_mul_right (μ.mono ?_) _
      rintro x ⟨hx,j,yes⟩
      exact ⟨j,mem_univ _,hx,yes⟩
    _ ≤ (B : ℝ≥0∞) * ∑ j, μ.value (fun x ↦ r x ∧ hit (C j) x) :=
      mul_le_mul_right (μ.exists_le (fun j x ↦ r x ∧ hit (C j) x) univ) _
    _ ≤ ∑ _ : Fin N, (1 : ℝ≥0∞) := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ ↦ μ.rare_single hit p fallback valid _ (C j)
    _ = _ := by simp

theorem compare (B : Nat) {N : Nat} (C : Fin N → I) (r : X → Prop) :
    (B : ℝ≥0∞) * μ.value (fun x ↦ r x ∧ μ.rare hit p fallback B x) ≤
      B * μ.value (fun x ↦ r x ∧ miss p hit C x) + N := by
  rw [μ.split _ (fun x ↦ ∃ j, hit (C j) x),mul_add,add_comm]
  refine add_le_add (mul_le_mul_right (μ.mono ?_) _)
    ((mul_le_mul_right (μ.mono fun _ h ↦ ⟨h.1.2,h.2⟩) _).trans
      (μ.rare_directory hit p fallback valid B C))
  exact fun _ h ↦ ⟨h.1.1,h.1.2.1,fun j yes ↦ h.2 ⟨j,yes⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights
