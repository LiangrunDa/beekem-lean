module

public import Proofs.BeeKEM.Security.PhasePrivateWindowMenu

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (i d : Nat)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Oracle.RandomBits (clipped)

def rawTests (j : Nat) : Randomize.Original P bits m q h (Private.Ideal.span S m q h i d) :=
  fun b z k ↦ Private.Ideal.rawTests (q := q) hh S i d (A (clipped q z k)) j b z k

def rawCode (b : Bool) (j : Nat) :
    Compile.Original.Devices (rawTests (q := q) hh S i d A j b) :=
  fun z k ↦ Private.Ideal.rawCode hh S room i d (A (clipped q z k)) b j z k

def flexTests (j : Nat) : Randomize.Derived P bits m q h (Private.Ideal.span S m q h i d) :=
  fun b z k ↦ Private.Ideal.flexTests (q := q) hh S i d (T (clipped q z k)) j b z k

def flexCode (b : Bool) (j : Nat) :
    Flex.Machine.Devices (flexTests (q := q) hh S i d T j b) :=
  fun z k ↦ Private.Ideal.flexCode hh S room i d (T (clipped q z k)) b j z k

def rawBranch (b : Bool) (j : Nat) : Randomize.Original P bits m q h (Private.Ideal.span S m q h i d) :=
  fun _ ↦ rawTests hh S i d A j b

def flexBranch (b : Bool) (j : Nat) : Randomize.Derived P bits m q h (Private.Ideal.span S m q h i d) :=
  fun _ ↦ flexTests hh S i d T j b

def raw (unit : Nat → Nat) (a : Nat × Nat × Bool) : Atomic.Original.Entry P bits :=
  rawEntry (D := rawBranch hh S a.1 a.2.1 A a.2.2) (menu q A)
    (rawCode hh S room a.1 a.2.1 A a.2.2) unit

def flex (unit : Nat → Nat) (a : Nat × Nat × Bool) : Atomic.Tagged.Entry P bits :=
  flexEntry (D := flexBranch hh S a.1 a.2.1 T a.2.2) (menu q T)
    (flexCode hh S room a.1 a.2.1 T a.2.2) unit

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
