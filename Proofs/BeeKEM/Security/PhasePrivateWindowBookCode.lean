module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMeter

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
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

def rawTests (j : Nat) :
    Randomize.Original P bits m q h (Phase.width bits q (fun _ ↦ 1) L) :=
  fun b z k ↦ ByKey.rawTests (cuts q)
    (H.choices P bits h j) hh S.e S.fill S.pad
    (rawPlayer q (A (clipped q z k)) j) b z k

def rawCode (b : Bool) (j : Nat) :
    Compile.Original.Devices (rawTests H hh S A j b) :=
  fun z k ↦ ByKey.Meter.rawDevices (schedule q)
    (H.build P bits h j) hh S.e S.fill S.pad
    (fix (A (clipped q z k)) j) b z k

def flexTests (j : Nat) :
    Randomize.Derived P bits m q h (Phase.width bits q (fun _ ↦ 1) L) :=
  fun b z k ↦ ByKey.flexTests (cuts q)
    (ByKey.lift (H.choices P bits h j)) hh S.e S.enc S.fill S.pad
    (flexPlayer (T (clipped q z k)) j) b z k

def flexCode (b : Bool) (j : Nat) :
    Flex.Machine.Devices (flexTests H hh S T j b) :=
  fun z k ↦ ByKey.Meter.flexDevices (schedule q)
    (ByKey.Meter.lifted (H.build P bits h j)) hh S.e S.enc S.fill S.pad
    (fix (T (clipped q z k)) j) b z k

def rawBranch (b : Bool) (j : Nat) : Randomize.Original P bits m q h (Phase.width bits q (fun _ ↦ 1) L) :=
  fun _ ↦ rawTests H hh S A j b

def flexBranch (b : Bool) (j : Nat) : Randomize.Derived P bits m q h (Phase.width bits q (fun _ ↦ 1) L) :=
  fun _ ↦ flexTests H hh S T j b

def raw (unit : Nat → Nat) (b : Bool) : Atomic.Original.Entry P bits :=
  rawEntry (D := rawBranch H hh S A b) (menu q A)
    (rawCode H hh S A b) unit

def flex (unit : Nat → Nat) (b : Bool) : Atomic.Tagged.Entry P bits :=
  flexEntry (D := flexBranch H hh S T b) (menu q T)
    (flexCode H hh S T b) unit

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
