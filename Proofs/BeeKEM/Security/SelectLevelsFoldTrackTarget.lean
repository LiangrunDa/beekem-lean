module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackOnce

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

section
variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
variable {X I : Nat → Type} [∀ z, DecidableEq (I z)]

theorem FlexFixed.trim (good : FlexFixed hh S u s T) (F : Route.Plans P bits m X I)
    (d : ∀ z, I z) : FlexFixed hh S u s (Route.flex F d T) := by
  intro z j x
  rw [Route.flex_player]
  exact (good z j x).trim _ _

theorem RawFixed.trim (good : RawFixed hh S u s A) (F : Route.Plans P bits m X I)
    (d : ∀ z, I z) : RawFixed hh S u s (Route.raw F d q A) := by
  intro z j x
  rw [Route.raw_player]
  exact (good z j x).trim _ _

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r)

include pb pm pq pr

theorem flex_target (ready : FlexFast T) (good : FlexRuns hh S u s T) :
    ∃ Y : FlexCase P bits m q, FlexFixed hh S (image u) s Y.player ∧
      ∀ z, flexKI S hh T z (s.win z) ≤
        (Target.factor m q z : ℝ≥0∞) * flexKI S hh Y.player z (s.win z) := by
  obtain ⟨C,cost,one,keep,le⟩ := flex_once S hh pb pq pr ready good
  obtain ⟨ok,left,valid⟩ := Target.flex_active C one cost
  obtain ⟨d,bd⟩ := Route.flex_bound (Target.routes P bits m q) _ S hh left s.win
  have retain := keep.trim (Target.tests P bits m) (fun _ ↦ true)
  refine ⟨⟨_,d,_,ok.guard ((Target.fast P bits pm pq).paid d) false,Target.flex_before valid d⟩,
    retain.trim (Target.routes P bits m q) d,fun z ↦ ?_⟩
  rw [Target.factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.flex_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

theorem raw_target (ready : RawFast q A) (good : RawRuns hh S u s A) :
    ∃ Y : RawCase P bits m q, RawFixed hh S (image u) s Y.player ∧
      ∀ z, rawKI S hh A q z (s.win z) ≤
        (Target.factor m q z : ℝ≥0∞) * rawKI S hh Y.player q z (s.win z) := by
  obtain ⟨C,cost,one,keep,le⟩ := raw_once S hh pb pq pr ready good
  obtain ⟨ok,left,valid⟩ := Target.raw_active C one cost
  obtain ⟨d,bd⟩ := Route.raw_bound (Target.routes P bits m q) _ S hh left s.win
  have retain := keep.trim (Target.tests P bits m) (fun _ ↦ true)
  refine ⟨⟨_,d,_,ok.guard ((Target.fast P bits pm pq).paid d) false,Target.raw_before valid d⟩,
    retain.trim (Target.routes P bits m q) d,fun z ↦ ?_⟩
  rw [Target.factor,Nat.cast_mul,mul_assoc]
  specialize bd z
  rw [Target.raw_ki C S hh one] at bd
  exact (le z).trans (mul_le_mul_right bd _)

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
