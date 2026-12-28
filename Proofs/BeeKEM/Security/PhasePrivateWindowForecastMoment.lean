module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastCounted
public import Proofs.BeeKEM.Security.PhasePrivateWindowMomentTail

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

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

namespace Forecast

namespace Moment

open Counting.Moment
open Sampler.Bucket (half up half_poly)

variable (d : Nat)

def allowance (i z : Nat) := d * (i * Nat.clog 2 (z+1))
def errors (i : Nat) := d * i

theorem allowance_poly (i : Nat) : PolyBound (fun z ↦ 2^allowance d i z) := by
  have pn : PolyBound (fun z ↦ z) := ⟨1,0,fun z _ ↦ (pow_one z).symm.le⟩
  have ph := Many.Meter.pow_poly (Many.Meter.pow_poly (half_poly pn) i) d
  simpa only [allowance,half,mul_comm d,mul_comm i,pow_mul] using ph

section Local

variable {m q : Nat} (D : Forecast m q) (k : Nat) (t : Transcript (User m))

def price (z : Nat) : Option Nat :=
  if Common.clear q (Common.all m) k t then
    some (2^((D.undecided k t).card / d) * (z+1)^((D.mistakes k t).card / d))
  else none

theorem expensive (hd : 0 < d) (i z : Nat)
    (bad : ¬ D.Good k t (allowance d i z) (errors d i)) :
    high (z^i) (price d D k t z) = true := by
  unfold price
  split
  next h =>
    rw [high, decide_eq_true_eq]
    by_cases u : (D.undecided k t).card ≤ allowance d i z
    · have miss : d*i ≤ (D.mistakes k t).card :=
        le_of_not_ge (fun v ↦ bad ⟨h,u,v⟩)
      apply (Nat.pow_le_pow_left (Nat.le_succ z) i).trans
      apply (Nat.pow_le_pow_right (Nat.succ_pos z) ((Nat.le_div_iff_mul_le hd).mpr
        ((Nat.mul_comm _ _).le.trans miss))).trans
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    have many : Nat.clog 2 (z+1) * i ≤ (D.undecided k t).card / d := by
      rw [Nat.le_div_iff_mul_le hd,mul_comm _ d,mul_comm _ i]
      exact le_of_not_ge u
    calc
      z^i ≤ (half z)^i := Nat.pow_le_pow_left ((Nat.le_succ z).trans (up z)) _
      _ = 2^(Nat.clog 2 (z+1) * i) := (pow_mul _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < 2) many).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos z) _))
  next => rfl

end Local

end Moment

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
