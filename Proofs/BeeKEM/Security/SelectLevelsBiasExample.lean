module

public import Proofs.BeeKEM.Security.SelectLevelsBiasLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

namespace RootLog

def root (z : Nat) := Nat.sqrt (Nat.log 2 z)

theorem grows : Growing root := by
  refine ⟨fun _ _ le ↦ Nat.sqrt_le_sqrt (Nat.log_mono_right le),
    fun z ↦ (Nat.sqrt_le_self _).trans (Nat.log_le_self _ _),fun n ↦ ?_⟩
  exact ⟨2^(n^2),fun z hz ↦ Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide) hz)⟩

theorem cost (d z : Nat) (hz : 2 ≤ z) :
    Biased.factor (2^(root z*d)) (root z+1) ≤ z^((d+3)*2) := by
  let s := root z
  have pos : 1 ≤ s := Nat.sqrt_pos.mpr (Nat.log_pos (by decide) hz)
  have base : 2*(2*2^(s*d)+1) ≤ 2^(s*(d+3)) := by
    have grow : s*d+3 ≤ s*(d+3) := by rw [Nat.mul_add]; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) grow)
    rw [pow_add]
    have : 0 < 2^(s*d) := by positivity
    omega
  have len : s*(d+3)*(s+1) ≤ Nat.log 2 z*((d+3)*2) := by
    calc
      _ ≤ s*(d+3)*(s*2) := Nat.mul_le_mul_left _ (by omega)
      _ = s*s*((d+3)*2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.sqrt_le _)
  refine (Nat.pow_le_pow_left base (s+1)).trans ?_
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) len).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

def queries (d z : Nat) := 2^(root z*d)*(root z+1)+1

def budget (d : Nat) : Budgeted (queries d) (fun z ↦ root z + 1) where
  bias z := 2^(root z*d)
  enough z := by simp [queries]
  poly := ⟨(d+3)*2,2,cost d⟩

theorem subpower (d : Nat) : Subpower (queries d) :=
  subpower_iff.mpr ⟨root,grows,⟨budget d⟩⟩

theorem beyond_log : ¬ Cover.Logarithmic (Cover.need (queries 2)) := by
  rintro ⟨c,l,le⟩
  let n := c+l+1
  have high : l ≤ 2^(n^2) := by
    have h : n^2 < 2^(n^2) := Nat.lt_two_pow_self
    have g : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_self _
    omega
  have b := le _ high
  change queries 2 (2^(n^2)) - 1 ≤ Nat.log 2 ((2^(n^2))^c) at b
  simp only [queries,root,Nat.log_pow (by decide : 1 < 2),Nat.sqrt_eq',Nat.add_sub_cancel,
    ← pow_mul] at b
  have aux : n^2 ≤ 2^(n*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have big := Nat.mul_le_mul aux (show c+1 ≤ n+1 by omega)
  rw [Nat.mul_succ] at big
  have g : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_self _
  omega

end RootLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
