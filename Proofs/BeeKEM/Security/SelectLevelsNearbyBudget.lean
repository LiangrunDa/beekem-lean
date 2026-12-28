module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace EditBudget

variable {R J : Nat → Nat}

theorem height_le (q : Nat) : Nat.clog 2 (q+2) + 1 ≤ q+2 :=
  Nat.succ_le_succ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self)

theorem color_le (q R : Nat → Nat) (z : Nat) :
    (height q z)^(R z) ≤ Biased.factor (q z) (R z) := by
  apply Nat.pow_le_pow_left
  exact (height_le (q z)).trans (by omega)

def ofQueries (enough : ∀ z, q z-1 ≤ q z * R z)
    (cost : PolyBound (fun z ↦ Biased.factor (q z) (R z))) : EditBudget q R where
  mask := ⟨q,enough,cost⟩
  colors := by
    obtain ⟨d,l,le⟩ := cost
    exact ⟨d,l,fun z hz ↦ (color_le q R z).trans (le z hz)⟩

def atLog (pq : PolyBound q) : EditBudget q (logRadius q) :=
  ofQueries (Budgeted.atLog pq).enough (Budgeted.atLog pq).poly

def fixed (pq : PolyBound q) (n : Nat) : EditBudget q (fun _ ↦ n+1) :=
  ofQueries (fun z ↦ by rw [Nat.mul_succ]; omega)
    (Phase.Learning.BatchFit.Many.Meter.pow_poly
      ((PolyBound.const 2).mul (((PolyBound.const 2).mul pq).add (PolyBound.const 1))) _)

def restrict (D : EditBudget q R) (J : Nat → Nat)
    (le : ∀ z, min 1 (R z) ≤ J z ∧ J z ≤ R z) : EditBudget q J where
  mask := D.mask.restrict J le
  colors := by
    obtain ⟨d,l,b⟩ := D.colors
    exact ⟨d,l,fun z hz ↦ (Nat.pow_le_pow_right (Varying.positive q z) (le z).2).trans (b z hz)⟩

def scale (D : EditBudget q R) (n : Nat) : EditBudget q (fun z ↦ R z * (n+1)) where
  mask := {
    bias := D.mask.bias
    enough z := (D.mask.enough z).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)))
    poly := by
      simp only [Biased.factor,pow_mul]
      exact Phase.Learning.BatchFit.Many.Meter.pow_poly D.mask.poly _ }
  colors := by
    simp only [pow_mul]
    exact Phase.Learning.BatchFit.Many.Meter.pow_poly D.colors _

theorem growing_iff :
    Subpower q ↔ ∃ R, Growing R ∧ Nonempty (EditBudget q (fun z ↦ R z+1)) := by
  constructor
  · intro slow
    have pq := slow.poly
    choose start late using slow
    let R := fun z ↦ Nat.findGreatest (fun n ↦ start n ≤ z) z
    have rise : Monotone R := fun _ _ le ↦ Nat.findGreatest_mono (fun _ h ↦ le_trans h le) le
    have high (n : Nat) : ∃ l, ∀ z ≥ l, n ≤ R z := by
      refine ⟨max n (start n),fun z hz ↦ ?_⟩
      exact Nat.le_findGreatest (max_le_iff.mp hz).1 (max_le_iff.mp hz).2
    refine ⟨R,⟨rise,fun z ↦ Nat.findGreatest_le z,high⟩,
      ⟨(atLog pq).restrict _ (fun z ↦ ⟨?_,?_⟩)⟩⟩
    · exact le_trans (min_le_left _ _) (Nat.succ_pos _)
    apply Nat.succ_le_succ
    by_cases zero : R z = 0
    · exact zero.le.trans (Nat.zero_le _)
    have now : start (R z) ≤ z :=
      Nat.findGreatest_of_ne_zero (P := fun n ↦ start n ≤ z) (n := z) rfl zero
    exact Nat.le_log_of_pow_le (by omega) (late (R z) z now)
  rintro ⟨R,g,⟨D⟩⟩
  exact subpower_iff.mpr ⟨R,g,⟨D.mask⟩⟩

end EditBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
