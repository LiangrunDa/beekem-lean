module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFullSlow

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)

include pq pr in
theorem flex_tests (all : FlexAll hh S m q) (ready : FlexFast T) :
    Tests (Many.Trees.Signed.flexScore hh S T) q := by
  intro F
  rw [← window_iff]
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  let s := Pinned.Schedule.of q w pos
  have low := (all pr _ (FinalTests.flex_fast pq ready F s.pos)).1.schedule s.win s.pos
  simp only [← flex_gain] at low
  exact low

theorem flex_one (cmp : Simultaneous (Many.Trees.Signed.flexScore hh S T) q)
    (low : One (Many.Trees.Signed.flexScore hh S T) q) : UniformSmall (flexKI S hh T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := (window_iff ..).mpr (cmp.needed _ low)
  have eq : score (Many.Trees.Signed.flexScore hh S T) (FinalTests.event (Spot.always m q)) =
      totalFlex hh S T := by
    funext z k
    have e : FinalTests.event (Spot.always m q) z k = Game.Accept k true := by
      funext t
      simp only [FinalTests.event,EndFilter.scored,Spot.always,and_true]
    rw [score,e]
    exact (Many.flex_accept hh S T z k).symm
  rw [Phase.Private.flex_eq]
  refine small.mono fun z k _ ↦ ?_
  rw [magnitude,Disclosure.flex_capped (q := q) hh S T z k,eq]
  exact le_rfl

include pq pr in
theorem raw_tests (all : RawAll hh S m q) (ready : RawFast q A) :
    Tests (Many.Trees.Signed.rawScore hh S A q) q := by
  intro F
  rw [← window_iff]
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  let s := Pinned.Schedule.of q w pos
  have low := (all pr _ (FinalTests.raw_fast pq ready F s.pos)).1.schedule s.win s.pos
  simp only [← raw_gain] at low
  exact low

theorem raw_one (cmp : Simultaneous (Many.Trees.Signed.rawScore hh S A q) q)
    (low : One (Many.Trees.Signed.rawScore hh S A q) q) : UniformSmall (rawKI S hh A q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have small := (window_iff ..).mpr (cmp.needed _ low)
  have eq : score (Many.Trees.Signed.rawScore hh S A q) (FinalTests.event (Spot.always m q)) =
      totalRaw m q h hh S A := by
    funext z k
    have e : FinalTests.event (Spot.always m q) z k = Game.Accept k true := by
      funext t
      simp only [FinalTests.event,EndFilter.scored,Spot.always,and_true]
    rw [score,e]
    exact (Many.raw_accept hh S A q z k).symm
  rw [Phase.Private.raw_eq]
  refine small.mono fun z k _ ↦ ?_
  rw [magnitude,Disclosure.raw_capped (q := q) hh S A z k,eq]
  exact le_rfl

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
