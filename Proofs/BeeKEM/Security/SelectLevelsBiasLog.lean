module

public import Proofs.BeeKEM.Security.SelectLevelsBiasLower

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

def logRadius (q : Nat → Nat) (z : Nat) := Nat.log (q z+2) z + 1

theorem Subpower.poly (slow : Subpower q) : PolyBound q := by
  obtain ⟨l,le⟩ := slow 1
  refine ⟨1,l,fun z hz ↦ ?_⟩
  have bound := le z hz
  rw [pow_one] at bound ⊢
  omega

theorem logRadius_grows (slow : Subpower q) (n : Nat) :
    ∃ l, ∀ z ≥ l, n ≤ logRadius q z := by
  obtain ⟨l,le⟩ := slow n
  exact ⟨l,fun z hz ↦ Nat.le_succ_of_le (Nat.le_log_of_pow_le (by omega) (le z hz))⟩

theorem log_bound (q z : Nat) (pos : 1 ≤ z) :
    Biased.factor q (Nat.log (q+2) z+1) ≤ z^2*(q+2)^2 := by
  have le : 2*(2*q+1) ≤ (q+2)^2 := by ring_nf; omega
  refine (Nat.pow_le_pow_left le _).trans ?_
  rw [pow_succ,← pow_mul,Nat.mul_comm 2,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _)

def Budgeted.atLog (pq : PolyBound q) : Budgeted q (logRadius q) where
  bias := q
  enough z := by unfold logRadius; rw [Nat.mul_succ]; omega
  poly := by
    obtain ⟨c,l,le⟩ := pq.add (PolyBound.const 2)
    refine ⟨2+c*2,max 1 l,fun z hz ↦ ?_⟩
    obtain ⟨pos,hz⟩ := max_le_iff.mp hz
    rw [pow_add,pow_mul]
    exact (log_bound (q z) z pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le z hz) _))

theorem subpower_iff :
    Subpower q ↔ ∃ R, Growing R ∧ Nonempty (Budgeted q (fun z ↦ R z+1)) := by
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
      ⟨(Budgeted.atLog pq).restrict _ (fun z ↦ ⟨?_,?_⟩)⟩⟩
    · exact le_trans (min_le_left _ _) (Nat.succ_pos _)
    apply Nat.succ_le_succ
    by_cases zero : R z = 0
    · exact zero.le.trans (Nat.zero_le _)
    have now : start (R z) ≤ z :=
      Nat.findGreatest_of_ne_zero (P := fun n ↦ start n ≤ z) (n := z) rfl zero
    exact Nat.le_log_of_pow_le (by omega) (late (R z) z now)
  rintro ⟨R,g,⟨D⟩⟩
  apply D.subpower
  intro u
  obtain ⟨l,le⟩ := g.2.2 u
  exact ⟨l,fun z hz ↦ Nat.le_succ_of_le (le z hz)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
