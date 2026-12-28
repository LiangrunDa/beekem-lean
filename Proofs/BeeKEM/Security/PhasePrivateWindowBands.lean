module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookComplete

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

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Bands

variable (d : Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat)
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

def plan (m q : Nat → Nat) (d : Nat) :=
  Book.fixed (Traffic.ScanRows.Intervals.tables m q d)

theorem check (j z a : Nat) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
    let t := Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j z) ω false)
    (plan m q d).Fits j z a t ↔ Traffic.Bands.Mirror.Test d (q z) a t := by
  intro t
  have rep : Replayed t := by
    unfold t
    rw [← Last.single]
    exact Replayed.derived _ _ _ _ _ _ _
  exact Traffic.ScanRows.Intervals.fits_iff d z rep.serial

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def failure (j : Nat) : Amount :=
  Cap.amount q fun z a ↦
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Traffic.Bands.Mirror.Test d (q z) a
        (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j z) ω false))}

def Rare := UniformSmall (magnitude (Randomize.avg (count r) (failure d hh S f X)))

def RawRare := Rare (q := q) d hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexRare :=
  Rare d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

theorem rare_iff : Rare d hh S f r X ↔ (plan m q d).Rare hh S f r X := by
  have eq : failure d hh S f X = (plan m q d).rejection hh S f X := by
    funext j z k
    unfold failure Book.rejection Cap.amount
    apply congrArg (Measure.real _)
    ext ω
    exact not_congr (check d hh S f X j z _ ω).symm
  rw [Rare,eq]
  rfl

end Bands

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
