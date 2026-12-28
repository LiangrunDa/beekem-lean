module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookCode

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

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

def Fits (j z a : Nat) (x : Transcript (User (m z))) : Prop :=
  ∃ i, Between (H.field j z a) a (H.rows j z a) i x

def All : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    H.Fits j.val z a (Last.front a (Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false))

def RawAll := H.All hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexAll :=
  H.All hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def rejection (j : Nat) : Amount :=
  Cap.amount q fun z a ↦
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ H.Fits j z a (Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j z) ω false))}

def Rare := UniformSmall (magnitude (Randomize.avg (count r) (H.rejection hh S f X)))

def RawRare := H.Rare hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexRare :=
  H.Rare hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
