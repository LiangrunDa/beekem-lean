module

public import Proofs.BeeKEM.Security.PhasePrivateWindowCounting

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

variable (C : Models m q r) (a : Nat → Nat) (b : Nat)
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def failed : Counting.Rule m r := fun z j k t ↦
  let D := (C z j k).value
  !(Common.clear (q z) (Common.all (m z)) k t &&
    decide ((D.undecided k t).card ≤ a z) && decide ((D.mistakes k t).card ≤ b))

theorem failed_iff (z : Nat) (j : Fin (count r z)) (k : Nat) (t : Transcript (User (m z))) :
    failed C a b z j k t = true ↔ ¬ Fits C a b z j k t := by
  simp only [failed, Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Fits, Good,and_assoc]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ j z u, Game.QueryBound (X j z u) (q z+1))

include lim

theorem fraction_eq : Counting.fraction hh S f X (failed C a b) =
    fun z k ↦ mean (gap C a b hh S f X z k) := by
  funext z k
  rw [Counting.exact_fraction hh S f X _ lim]
  apply congrArg mean
  funext j
  simp only [failed_iff, gap]

theorem accurate_iff (i : Nat) :
    Accurate C a b hh S f X i ↔ Counting.At hh S f X (failed C a b) i := by
  rw [Accurate, ← fraction_eq C a b hh S f X lim]
  exact Counting.at_iff _ _ _ _ _ _

theorem rare_iff :
    Rare C a b hh S f X ↔ Filtered.Risk.SmallCount q (Counting.flag hh S f X (failed C a b)) := by
  rw [Rare, ← fraction_eq C a b hh S f X lim]
  exact Filtered.Risk.count_iff _ (Counting.positive S m q h r)
end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
