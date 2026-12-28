module

public import Proofs.BeeKEM.Security.SelectLevelsShareFirst

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type} [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop)
    (p : X → Prop) (fallback : X → I)

def Quiet (B n : Nat) : Prop :=
  ∀ i, (B : ℝ≥0∞) * μ.value (fun x ↦ μ.rest hit p n x ∧ hit i x) ≤ 1

theorem quiet_after (B : Nat) : ∃ n, μ.Quiet hit p B n :=
  ⟨2*B,μ.remainder hit p B⟩

noncomputable def cutoff (B : Nat) : Nat := by
  classical
  exact Nat.find (μ.quiet_after hit p B)

theorem cutoff_le (B : Nat) : μ.cutoff hit p B ≤ 2*B := by
  classical
  exact Nat.find_min' (μ.quiet_after hit p B) (show μ.Quiet hit p B (2*B) from μ.remainder hit p B)

theorem quiet (B : Nat) : μ.Quiet hit p B (μ.cutoff hit p B) := by
  classical
  exact Nat.find_spec (μ.quiet_after hit p B)

def Popular (B : Nat) (i : I) : Prop :=
  1 < (B : ℝ≥0∞) * μ.value (μ.block hit p fallback i)

theorem popular_before {B n : Nat} (lt : n < μ.cutoff hit p B) :
    μ.Popular hit p fallback B (μ.pick hit p n) := by
  classical
  have loud : ¬ μ.Quiet hit p B n := Nat.find_min (μ.quiet_after hit p B) lt
  unfold Quiet at loud
  push Not at loud
  obtain ⟨i,big⟩ := loud
  exact big.trans_le (mul_le_mul_right ((μ.pick_best hit p n i).trans
    (μ.block_now hit p fallback n)) _)

theorem block_sub (valid : ∀ x, p x → hit (fallback x) x) {i : I} {n : Nat}
    (new : ∀ j < n, μ.pick hit p j ≠ i) (x : X) (yes : μ.block hit p fallback i x) :
    μ.rest hit p n x ∧ hit i x := by
  refine ⟨?_,yes.2 ▸ μ.assigned hit p fallback (valid x yes.1)⟩
  by_contra no
  obtain ⟨j,lt,eq⟩ := μ.assign_earlier hit p fallback yes.1 no
  exact new j lt (eq.symm.trans yes.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration.Weights
