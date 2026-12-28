module

public import Proofs.BeeKEM.Security.SelectLevelsBiasMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

namespace Budgeted

open Biased (factor)

variable {R J : Nat → Nat} (D : Budgeted q R)

theorem linear (t r : Nat) : t * r + 1 ≤ factor t r := by
  unfold factor
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    have pos : 1 ≤ (2*(2*t+1))^r := Nat.one_le_pow _ _ (by omega)
    have aux := Nat.mul_le_mul_left ((2*(2*t+1))^r) (show t+1 ≤ 2*(2*t+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at aux
    have large := Nat.mul_le_mul_right t pos
    rw [Nat.one_mul] at large
    omega

include D in
theorem queries : PolyBound q := by
  obtain ⟨c,l,b⟩ := D.poly
  refine ⟨c,l,fun z hz ↦ le_trans ?_ (b z hz)⟩
  have h := (Nat.add_le_add_right (D.enough z) 1).trans (linear _ _)
  change q z ≤ factor (D.bias z) (R z)
  omega

include D in
theorem logarithmic : Cover.Logarithmic R := by
  obtain ⟨c,l,b⟩ := D.poly
  refine Cover.log_iff.mpr ⟨c,l,fun z hz ↦ le_trans ?_ (b z hz)⟩
  exact Nat.pow_le_pow_left (by omega) _

include D in
theorem radii : PolyBound R := by
  obtain ⟨c,l,b⟩ := Cover.log_iff.mp D.logarithmic
  exact ⟨c,l,fun z hz ↦ Nat.lt_two_pow_self.le.trans (b z hz)⟩

theorem shrink (t r j : Nat) (le : j ≤ r) :
    factor (t*(r/j+1)) j ≤ factor t r * factor t r := by
  have step : (r/j+1)^j ≤ factor t r := by
    calc
      _ ≤ (2^(r/j))^j := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = 2^(r/j*j) := (pow_mul _ _ _).symm
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
      _ ≤ factor t r := Nat.pow_le_pow_left (by omega) _
  unfold factor at *
  calc
    _ ≤ (2*(2*t+1)*(r/j+1))^j := by
      apply Nat.pow_le_pow_left
      ring_nf
      omega
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) le) step

def restrict (J : Nat → Nat) (bounds : ∀ z, min 1 (R z) ≤ J z ∧ J z ≤ R z) : Budgeted q J where
  bias z := D.bias z * (R z/J z + 1)
  enough z := by
    rw [Nat.mul_assoc]
    refine (D.enough z).trans (Nat.mul_le_mul_left _ ?_)
    by_cases pos : 0 < J z
    · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
    have := (bounds z).1
    omega
  poly := by
    obtain ⟨c,l,b⟩ := D.poly.mul D.poly
    exact ⟨c,l,fun z hz ↦ (shrink _ _ _ (bounds z).2).trans (b z hz)⟩

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
