module

public import Proofs.BeeKEM.Security.SelectLevelsSweepGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {X I : Type}

variable {μ : Weights X} {p r : X → Prop} {hit : I → X → Prop} {A B : Nat}

namespace Weights

variable [Fintype I] [Nonempty I] (μ : Weights X) (hit : I → X → Prop) (p : X → Prop)

theorem decrease (n : Nat) :
    μ.value (fun x ↦ μ.rest hit p n x ∧ hit (μ.pick hit p n) x) +
      μ.value (μ.rest hit p (n+1)) = μ.value (μ.rest hit p n) := by
  rw [rest_succ]
  exact (μ.split (μ.rest hit p n) (hit (μ.pick hit p n))).symm

theorem incremental (n : Nat) (i : I) :
    (n : ℝ≥0∞) * μ.value (fun x ↦ μ.rest hit p n x ∧ hit i x) +
      μ.value (μ.rest hit p n) ≤ μ.value p := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    have le : μ.value (fun x ↦ μ.rest hit p (n+1) x ∧ hit i x) ≤
        μ.value (fun x ↦ μ.rest hit p n x ∧ hit i x) :=
      μ.mono fun x hx ↦ ⟨μ.rest_le hit p (Nat.le_succ _) x hx.1,hx.2⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
    apply le_trans _ ih
    apply add_le_add (mul_le_mul_right le _)
    exact (add_le_add (le.trans (μ.pick_best hit p n i)) le_rfl).trans_eq (μ.decrease hit p n)

theorem remainder (B : Nat) (i : I) :
    (B : ℝ≥0∞) * μ.value (fun x ↦ μ.rest hit p (2*B) x ∧ hit i x) ≤ 1 := by
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  rw [mul_one,← mul_assoc,← Nat.cast_ofNat (n := 2),← Nat.cast_mul]
  exact le_self_add.trans ((μ.incremental hit p (2*B) i).trans (μ.bound p))

end Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
