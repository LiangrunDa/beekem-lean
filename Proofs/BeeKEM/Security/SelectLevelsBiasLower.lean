module

public import Mathlib.Data.Nat.Sqrt

public import Proofs.BeeKEM.Security.SelectLevelsBiasCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

def Subpower (q : Nat → Nat) : Prop := ∀ a : Nat, ∃ l, ∀ z ≥ l, (q z+2)^a ≤ z

namespace Budgeted

theorem absorb (r b a : Nat) (base : 2 ≤ b) (large : 3*a+1 ≤ Nat.sqrt r) :
    (b*(r+1))^a ≤ b^r := by
  let s := Nat.sqrt r
  have high : r+1 ≤ (s+1)^2 := Nat.lt_succ_sqrt' r
  have bs : s+1 ≤ b^s := (show s+1 ≤ 2^s from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left base _)
  have high' : r+1 ≤ b^(s*2) := by
    rw [pow_mul]
    exact high.trans (Nat.pow_le_pow_left bs _)
  have len : (s*2+1)*a ≤ r := by
    have lo : 3*a+1 ≤ s := large
    calc
      _ ≤ (s*3)*a := Nat.mul_le_mul_right _ (by omega)
      _ = s*(3*a) := Nat.mul_assoc _ _ _
      _ ≤ s*s := Nat.mul_le_mul_left _ (by omega)
      _ ≤ r := Nat.sqrt_le r
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left b high') a).trans ?_
  rw [Nat.mul_comm b,← pow_succ,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) len

theorem subpower {R : Nat → Nat} (D : Budgeted q R)
    (grows : ∀ u, ∃ l, ∀ z ≥ l, u ≤ R z) : Subpower q := by
  obtain ⟨c,i,bound⟩ := D.poly
  intro a
  let n := a*(c+1)
  obtain ⟨j,large⟩ := grows ((3*n+1)^2)
  refine ⟨max 1 (max i j),fun z hz ↦ ?_⟩
  obtain ⟨one,hij⟩ := max_le_iff.mp hz
  obtain ⟨hi,hj⟩ := max_le_iff.mp hij
  let b := 2*(2*D.bias z+1)
  have step : q z + 2 ≤ b*(R z+1) := by
    rw [Nat.mul_succ]
    have hr : 1 ≤ R z := le_trans (Nat.one_le_pow _ _ (by omega)) (large z hj)
    have prod := Nat.mul_le_mul_right (R z) (show D.bias z+1 ≤ b by unfold b; omega)
    rw [Nat.succ_mul] at prod
    have enough := D.enough z
    unfold b at *
    omega
  have h : ((q z+2)^a)^(c+1) ≤ z^(c+1) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left step n).trans
      ((absorb (R z) b n (by unfold b; omega) (Nat.le_sqrt'.mpr (large z hj))).trans
        ((bound z hi).trans (Nat.pow_le_pow_right one (Nat.le_succ _))))
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero _)).mp h

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
