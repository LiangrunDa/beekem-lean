module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideCheckOnly

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexGaps (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Library m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → WindowSmall q (flexGap hh S T (excluded D))

include pm pq room in
theorem flex_test (pb : PolyBound bits) (D : Library m q)
    (one : Immediate.FlexCheck S m (expanded m q)) :
    Target.FlexTest hh S m q ↔ FlexGaps hh S D := by
  rw [← Target.flex_ki_iff pm pb pq]
  exact ⟨fun all _ pr _ _ fast ↦ (flex_check pm pq room pb one D pr fast).mp (all pr _ fast),
    fun all _ pr _ _ fast ↦ (flex_check pm pq room pb one D pr fast).mpr (all pr _ fast)⟩

def RawGaps (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Library m q) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r),
    RawFast q A → WindowSmall q (rawGap hh S A q (excluded D))

include pm pq room in
theorem raw_test (pb : PolyBound bits) (D : Library m q)
    (one : Immediate.RawCheck S m (expanded m q)) :
    Target.RawTest hh S m q ↔ RawGaps hh S D := by
  rw [← Target.raw_ki_iff pm pb pq]
  exact ⟨fun all _ pr _ _ fast ↦ (raw_check pm pq room pb one D pr fast).mp (all pr _ fast),
    fun all _ pr _ _ fast ↦ (raw_check pm pq room pb one D pr fast).mpr (all pr _ fast)⟩

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
