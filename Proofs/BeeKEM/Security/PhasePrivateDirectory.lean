module

public import Proofs.BeeKEM.Security.PhasePrivateTrain
public import Proofs.BeeKEM.Security.PhasePrivatePermit
public import Proofs.BeeKEM.Security.PhaseCostPruneSampling
public import Proofs.BeeKEM.Security.OracleRandomBitsCapPrune

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

def rawPlayer (q : Nat → Nat) (A : Original P bits m σ r) (i : Nat) := originals q (fix A i)
def flexPlayer (T : Tagged P bits m q σ r) (i : Nat) := tagged (fix T i)

def plan (J : Cuts q N) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (c : Algorithm bits m q N) (d : Nat)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) :=
  Prune.fit P h c.plan (Joint.records J hh S.K S.e f X (S.T.draws m q h))
    (width_pos bits q (S.T.positive m q h)) (BatchFit.trials m q c.groups c.width d)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (D : Schedules J) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (c : Algorithm bits m q N) (d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

local notation "w" => S.T.width m q h
local notation "pw" => S.T.positive m q h
local notation "t" => BatchFit.trials m q c.groups c.width d
local notation "base" => BatchFit.rolls bits m q w c.groups c.width d
local notation "span" => BatchFit.slots bits m q N w c.groups c.width d

def rawTests (J : Cuts q N) (i : Nat) : Randomize.Original P bits m q h span :=
  Randomize.raw base fun j ↦ ByKey.Audit.rawTests J (fun _ _ _ ↦ false)
    (plan J hh S c d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A i z) j)
    hh S.e S.fill S.pad (rawPlayer q A i)

def flexTests (J : Cuts q N) (i : Nat) : Randomize.Derived P bits m q h span :=
  Randomize.flex base fun j ↦ ByKey.Audit.flexTests J (fun _ _ _ ↦ false)
    (ByKey.lift (plan J hh S c d (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (flexPlayer T i) j)) hh S.e S.enc S.fill S.pad (flexPlayer T i)

def rawCode (i : Nat) : Compile.Original.Devices (rawTests hh S c d A J i false) :=
  let Y := simulate D hh S.fill (fun z ↦ plain (S.e z)) S.pad
    (Lottery.Audit.original q (fix A i)) (S.T.program m q h)
    (fun z ↦ every_valid (S.consistent z) (S.law.exact m q h S.independent z)) room
    (f := fun _ ↦ Data.unchanged) (e := S.e) (fun z ↦ plain_matches (S.e z))
  let V := Prune.Meter.raw P h c.run Y (width_pos bits q pw) t
  Randomize.Meter.rawDevices D V (Mode.score (C := fun _ _ _ _ ↦ false)) hh
    S.e S.fill S.pad (fix A i) false (by simp)

def flexCode (i : Nat) : Flex.Machine.Devices (flexTests hh S c d T J i false) :=
  let Y := simulate D hh S.fill (fun z ↦ derived (S.enc z)) S.pad
    (fix T i) (S.T.program m q h)
    (fun z ↦ every_valid (S.consistent z) (S.law.exact m q h S.independent z)) room
    (f := fun z ↦ Derived.transform (S.enc z) (S.decode z)) (e := S.e)
    (fun z ↦ derived_matches (S.enc z) (S.parse z))
  let V := Prune.Meter.flex P h c.run Y (width_pos bits q pw) t
  Randomize.Meter.flexDevices D V (Mode.score (C := fun _ _ _ _ ↦ false)) hh
    S.e S.enc S.fill S.pad (fix T i) false (by simp)

variable (U : Algorithms ι bits m q N) (unit : Nat → Nat)

def raw (a : ι × Nat) : Atomic.Original.Entry P bits :=
  rawEntry (D := rawTests hh S (U a.1 a.2) a.2 A J) A
    (rawCode D hh S room (U a.1 a.2) a.2 A) unit

def flex (a : ι × Nat) : Atomic.Tagged.Entry P bits :=
  flexEntry (D := flexTests hh S (U a.1 a.2) a.2 T J) T
    (flexCode D hh S room (U a.1 a.2) a.2 T) unit

end Proofs.BeeKEM.Security.Live.Phase.Private
