module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (TraceCode TapeCode Primitive every_valid)
open Lottery (RawPolicy FlexPolicy Short)
open Cost (Tick ViewBound)
open BatchFit.Meter (Codes Fast)
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

open Oracle
open Randomize.Meter (Mode RawPermit FlexPermit RawCert FlexCert)
open Ordinary (table)

def mode (bits q w : Nat → Nat) :
    Mode w (fun _ _ _ _ ↦ true : Nat → Audit bits q (fun _ ↦ 1)) true :=
  .audit ⟨fun _ _ _ _ ↦ ⟨true,1⟩,fun _ _ _ _ ↦ rfl⟩

theorem mode_fast (bits q w : Nat → Nat) : (mode bits q w).Fast :=
  ⟨_,PolyBound.const 1,fun _ _ _ _ _ ↦ le_rfl⟩

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (A : Sampling.Setup P bits)

section Programs

variable (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) < h z)

def plainTrace (X : Actor.Original P bits m σ) :=
  simulate hh A.fill (fun z ↦ plain (A.e z)) A.pad (Lottery.Audit.original q X)
    (A.T.program m q h) (fun z ↦ every_valid (A.consistent z)
      (A.law.exact m q h A.independent z)) room (fun z ↦ plain_matches (A.e z))

def derivedTrace (X : DerivedCode P bits m q σ) :=
  simulate hh A.fill (fun z ↦ derived (A.enc z)) A.pad X
    (A.T.program m q h) (fun z ↦ every_valid (A.consistent z)
      (A.law.exact m q h A.independent z)) room (fun z ↦ derived_matches (A.enc z) (A.parse z))

end Programs

def steps (m q : Nat → Nat) (i d : Nat) :=
  trials m q (count m q i d) (fun _ ↦ 1) d

def seeds (m q h : Nat → Nat) (i d : Nat) :=
  rolls bits m q (A.T.width m q h) (count m q i d) (fun _ ↦ 1) d

variable (q h)

inductive Raw (Z : RawPolicy P bits m σ) (i d : Nat) :
    RawPermit P bits m q h (fun _ ↦ 1) (count m q i d) (seeds A m q h i d) where
  | build (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
      (X : Actor.Original P bits m σ) (ok : A.Fast) (base : Z.base A.e A.fill A.pad)
      (actor : RawPolicy.Allowed Z q X) :
      Raw Z i d (Direct.cuts q) (Direct.schedule q) (fun _ _ _ _ ↦ true) _
        (raw P h (codes bits m q i d) (plainTrace A hh room X)
          (A.T.positive m q h) (steps m q i d)) (mode _ _ _)

inductive Flex (Z : FlexPolicy P bits m q σ) (i d : Nat) :
    FlexPermit P bits m q h (fun _ ↦ 1) (count m q i d) (seeds A m q h i d) where
  | build (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
      (X : DerivedCode P bits m q σ) (ok : A.Fast) (base : Z.base A.enc A.fill A.pad)
      (actor : FlexPolicy.Allowed Z X) :
      Flex Z i d (Direct.cuts q) (Direct.schedule q) (fun _ _ _ _ ↦ true) _
        (flex P h (codes bits m q i d) (derivedTrace A hh room X)
          (A.T.positive m q h) (steps m q i d)) (mode _ _ _)

def original (Z : RawPolicy P bits m σ) (a : Nat × Nat) : Atomic.Original.Entry P bits :=
  Atomic.Original.entry (RawCert (Raw q h A Z a.1 a.2) Z true) Z.unit

def tagged (Z : FlexPolicy P bits m q σ) (a : Nat × Nat) : Atomic.Tagged.Entry P bits :=
  Atomic.Tagged.entry (FlexCert (Flex q h A Z a.1 a.2) Z A.e true) Z.unit

section Stability

variable {i d : Nat}

theorem raw_permitted {Z : RawPolicy P bits m σ} {J R C U V b G}
    (admit : Raw q h A Z i d J R C U V (both := b) G) :
    C = (fun _ _ _ _ ↦ true) ∧ ∀ j z k, U j z k = U j z (cap (q z+1) k) := by
  cases admit
  exact ⟨rfl,stable _ _ _ _⟩

theorem flex_permitted {Z : FlexPolicy P bits m q σ} {J R C U V b G}
    (admit : Flex q h A Z i d J R C U V (both := b) G) :
    C = (fun _ _ _ _ ↦ true) ∧ ∀ j z k, U j z k = U j z (cap (q z+1) k) := by
  cases admit with
  | build hh room X =>
    refine ⟨rfl,?_⟩
    intro j z k
    have eq := stable (P := P) (h := h) (plans m q i d)
      (table A hh (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X))
      (A.T.positive m q h) (steps m q i d) j z k
    funext u tag
    exact congrFun eq u

theorem raw_directory (Z : RawPolicy P bits m σ) :
    RandomBits.Original.Directory (original q h A Z) (RandomBits.clipped q) := by
  intro s
  apply RandomBits.Original.random
  intro J R C U V X admit hh e fill pad player lim coverage _ z k _ i
  obtain ⟨rfl,trained⟩ := raw_permitted q h A admit
  exact Cap.raw_audit_eq J _ (U i.val) hh e fill pad player
    (fun _ _ ↦ rfl) (trained i.val) lim coverage z k

theorem flex_directory (Z : FlexPolicy P bits m q σ) :
    RandomBits.Tagged.Directory (tagged q h A Z) (RandomBits.clipped q) := by
  intro s
  apply RandomBits.Tagged.random
  intro J R C U V X admit hh enc fill pad player lim coverage _ z k _ i
  obtain ⟨rfl,trained⟩ := flex_permitted q h A admit
  exact Cap.flex_audit_eq J _ (U i.val) hh A.e enc fill pad player
    (fun _ _ ↦ rfl) (trained i.val) lim coverage z k

end Stability

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
