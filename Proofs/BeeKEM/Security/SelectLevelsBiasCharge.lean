module

public import Proofs.BeeKEM.Security.SelectLevelsBiasControl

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

def charge (q R : Nat → Nat) (z : Nat) :=
  (Nat.log 2 ((q z - 1) / R z + 1) + 1) * R z

variable {R : Nat → Nat}

theorem lower (D : Budgeted q R) (z : Nat) :
    2 ^ charge q R z ≤ factor (D.bias z) (R z) := by
  have le : (q z - 1)/R z ≤ D.bias z :=
    (Nat.div_le_div_right (D.enough z)).trans (by
      by_cases pos : 0 < R z
      · exact (Nat.mul_div_cancel _ pos).le
      simp [Nat.eq_zero_of_not_pos pos])
  unfold charge factor
  rw [pow_mul,pow_succ]
  apply Nat.pow_le_pow_left
  have bound := Nat.pow_log_le_self 2 (x := (q z-1)/R z + 1) (Nat.succ_ne_zero _)
  omega

theorem upper (t r : Nat) :
    factor (t+1) r ≤ (2 ^ ((Nat.log 2 (t+1) + 1)*r))^4 := by
  let a := Nat.log 2 (t+1)+1
  have near : t+1 < 2^a := Nat.lt_pow_succ_log_self (by decide) _
  have b : 2*(2*(t+1)+1) ≤ 2^(a*4) := by
    have pos : 1 ≤ a := Nat.succ_pos _
    have e : a+3 ≤ a*4 := by omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
    rw [pow_add]
    omega
  unfold factor
  rw [← pow_mul,Nat.mul_right_comm _ r,pow_mul]
  exact Nat.pow_le_pow_left b _

theorem criterion :
    Nonempty (Budgeted q R) ↔
      (∀ z, R z = 0 → q z ≤ 1) ∧ Cover.Logarithmic (charge q R) := by
  constructor
  · rintro ⟨D⟩
    obtain ⟨c,l,b⟩ := D.poly
    refine ⟨fun z zero ↦ ?_,Cover.log_iff.mpr ⟨c,l,fun z hz ↦ (lower D z).trans (b z hz)⟩⟩
    have h := D.enough z
    rw [zero,Nat.mul_zero] at h
    omega
  rintro ⟨zero,slow⟩
  refine ⟨⟨fun z ↦ (q z-1)/R z + 1,?_,?_⟩⟩
  · intro z
    by_cases pos : 0 < R z
    · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
    have := zero z (by omega)
    omega
  obtain ⟨c,l,b⟩ := Cover.log_iff.mp slow
  refine ⟨c*4,l,fun z hz ↦ ?_⟩
  rw [pow_mul]
  exact (upper _ _).trans (Nat.pow_le_pow_left (b z hz) _)

end Budgeted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
