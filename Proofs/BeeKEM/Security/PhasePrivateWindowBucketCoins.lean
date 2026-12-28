module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBucketDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler.Bucket

open Pack.Labeling (Buckets Limits Site)
open Joint (limits)
open Joint.Meter.Color (Lookup)
open Peel.Product
open Lottery.Retry (Dense hits)

def threshold {u : Nat} (c : Nat) (v : Fin u) := decide (v.val < c)

theorem count_threshold {c u : Nat} (le : c ≤ u) :
    (hits (threshold (u := u) c)).card = c := by
  conv_rhs => rw [← Finset.card_range c]
  apply Finset.card_bij (fun v _ ↦ v.val)
  · intro v h
    exact Finset.mem_range.mpr (of_decide_eq_true (Finset.mem_filter.mp h).2)
  · exact fun _ _ _ _ h ↦ Fin.ext h
  intro n hn
  have lt := Finset.mem_range.mp hn
  exact ⟨⟨n,lt.trans_le le⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true lt⟩,rfl⟩

theorem threshold_chance {c u : Nat} (le : c ≤ u) (b : Bool) :
    chance (threshold (u := u) c) b = (if b then (c:ℝ) else (u:ℝ)-c) / u := by
  cases b
  · let f := threshold (u := u) c
    have sub : (Lottery.Retry.misses f).card = u-c := by
      have eq := Lottery.Retry.split f
      rw [count_threshold le] at eq
      omega
    change ((Lottery.Retry.misses f).card : ℝ) / u = ((u:ℝ)-c) / u
    rw [sub,Nat.cast_sub le]
  change ((hits (threshold c (u := u))).card : ℝ) / u = (c:ℝ) / u
  rw [count_threshold le]

def half (n : Nat) := 2^Nat.clog 2 (n+1)
def chunk (n : Nat) := Nat.clog 2 (n+1)+1

theorem up (n : Nat) : n+1 ≤ half n := Nat.le_pow_clog (by decide) _
theorem full (n : Nat) : 2^chunk n = 2 * half n := pow_succ' _ _
theorem down (n : Nat) : half n ≤ 2*(n+1) := by
  unfold half
  cases eq : Nat.clog 2 (n+1) with
  | zero => simp; omega
  | succ l =>
    rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact (Nat.pow_lt_of_lt_clog (by omega : l < Nat.clog 2 (n+1))).le

theorem chunk_poly {n : Nat → Nat} (pn : PolyBound n) : PolyBound (fun z ↦ chunk (n z)) :=
  (pn.add (PolyBound.const 1)).clog_two.add (PolyBound.const 1)

theorem half_poly {n : Nat → Nat} (pn : PolyBound n) : PolyBound (fun z ↦ half (n z)) := by
  obtain ⟨c,u,le⟩ := (PolyBound.const 2).mul (pn.add (PolyBound.const 1))
  exact ⟨c,u,fun z hz ↦ (down (n z)).trans (le z hz)⟩

variable {n : Nat}

def coins (H : Fin n → Bool) (i : Fin n) : Fin (2^chunk n) → Bool :=
  threshold (if H i then half n else 1)

theorem fair {H : Fin n → Bool} {i : Fin n} (yes : H i = true) (b : Bool) :
    chance (coins H i) b = 1/2 := by
  have p : 0 < (half n : ℝ) := by exact_mod_cast ((Nat.succ_pos n).trans_le (up n))
  unfold coins
  rw [ite_eq_left yes,threshold_chance (by rw [full]; omega),full]
  cases b <;> simp only [Nat.cast_mul,Nat.cast_ofNat, ↓reduceIte,Bool.false_eq_true] <;>
    field_simp
  ring

theorem biased {H : Fin n → Bool} {i : Fin n} (no : ¬ H i = true) (b : Bool) :
    chance (coins H i) b =
      (if b then 1 else 2*(half n : ℝ)-1) / (2*half n) := by
  unfold coins
  rw [ite_eq_right no,threshold_chance (Nat.two_pow_pos _),full]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

end Sampler.Bucket

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
