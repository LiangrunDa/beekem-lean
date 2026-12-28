module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingUniform
public import Proofs.BeeKEM.Security.PhasePrivateFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (i d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def span (S : Setup P bits) (m q h : Nat → Nat) (i d : Nat) :=
  BatchFit.slots bits m q (fun _ ↦ 1) (S.T.width m q h) (Training.count m q i d)
    (fun _ ↦ 1) d

def plan (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) :=
  Training.fit P h (Training.plans m q i d) (Ordinary.table S hh f X)
    (S.T.positive m q h) (steps m q i d)

def rawTests (j : Nat) : Randomize.Original P bits m q h (span S m q h i d) :=
  Randomize.raw (seeds S m q h i d) fun s ↦
    ByKey.Audit.rawTests (Filtered.Direct.cuts q) (fun _ _ _ ↦ true)
      (plan hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z) s)
      hh S.e S.fill S.pad (rawPlayer q A j)

def flexTests (j : Nat) : Randomize.Derived P bits m q h (span S m q h i d) :=
  Randomize.flex (seeds S m q h i d) fun s ↦
    ByKey.Audit.flexTests (Filtered.Direct.cuts q) (fun _ _ _ ↦ true)
      (ByKey.lift (plan hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z))
        (flexPlayer T j) s)) hh S.e S.enc S.fill S.pad (flexPlayer T j)

def rawCode (b : Bool) (j : Nat) :
    Compile.Original.Devices (rawTests (q := q) hh S i d A j b) :=
  let Y := plainTrace S hh room (fix A j)
  let V := Training.Meter.raw P h (Training.codes bits m q i d)
    Y (S.T.positive m q h) (steps m q i d)
  Randomize.Meter.rawDevices (Filtered.Direct.schedule q) V (mode _ _ _)
    hh S.e S.fill S.pad (fix A j) b (fun _ ↦ rfl)

def flexCode (b : Bool) (j : Nat) : Flex.Machine.Devices (flexTests hh S i d T j b) :=
  let Y := derivedTrace S hh room (fix T j)
  let V := Training.Meter.flex P h (Training.codes bits m q i d)
    Y (S.T.positive m q h) (steps m q i d)
  Randomize.Meter.flexDevices (Filtered.Direct.schedule q) V (mode _ _ _)
    hh S.e S.enc S.fill S.pad (fix T j) b (fun _ ↦ rfl)

def rawBranch (b : Bool) (j : Nat) : Randomize.Original P bits m q h (span S m q h i d) :=
  fun _ ↦ rawTests hh S i d A j b

def flexBranch (b : Bool) (j : Nat) : Randomize.Derived P bits m q h (span S m q h i d) :=
  fun _ ↦ flexTests hh S i d T j b

def raw (unit : Nat → Nat) (a : Nat × Nat × Bool) : Atomic.Original.Entry P bits :=
  rawEntry (D := rawBranch hh S a.1 a.2.1 A a.2.2) A
    (rawCode hh S room a.1 a.2.1 A a.2.2) unit

def flex (unit : Nat → Nat) (a : Nat × Nat × Bool) : Atomic.Tagged.Entry P bits :=
  flexEntry (D := flexBranch hh S a.1 a.2.1 T a.2.2) T
    (flexCode hh S room a.1 a.2.1 T a.2.2) unit

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
