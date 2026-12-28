module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackStage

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (pr : PolyBound r)

include pb pq pr

theorem flex_once (ready : FlexFast T) (good : FlexRuns hh S u s T) :
    ∃ B : Tagged P bits m q (Single.State P m σ) (fun _ ↦ 0),
      FlexFast B ∧ FlexOnce B ∧ FlexFixed hh S (image u) s B ∧
      ∀ z, flexKI S hh T z (s.win z) ≤ (half (q z) : ℝ≥0∞) * flexKI S hh B z (s.win z) := by
  let C := freeze q s.win (Single.flex T)
  have cost : FlexFast C := freeze_flex s.win _ pq (flex_ready T pb pq pr ready)
  have one : FlexOnce C := flex_once_freeze s.win _ (Single.flex_once T)
  obtain ⟨j,le⟩ := pin_flex_ki C (fun _ ↦ 0) S hh s.win
  refine ⟨_,pin_flex C (fun _ ↦ 0) j (Extra.poly _ _ pr (coins_poly pb pq)) cost,
    pin_once_flex C (fun _ ↦ 0) j one,good.freeze.pin j,fun z ↦ ?_⟩
  rw [Single.flex_ki T S hh z (s.win z)]
  apply mul_le_mul_right
  have eq := flex_actor_cap T s.win z
  specialize le z
  unfold flexKI at le
  unfold C at le
  rw [eq] at le
  exact le

theorem raw_once (ready : RawFast q A) (good : RawRuns hh S u s A) :
    ∃ B : Phase.Private.Original P bits m (Single.State P m σ) (fun _ ↦ 0),
      RawFast q B ∧ RawOnce q B ∧ RawFixed hh S (image u) s B ∧
      ∀ z, rawKI S hh A q z (s.win z) ≤ (half (q z) : ℝ≥0∞) * rawKI S hh B q z (s.win z) := by
  let C := freeze q s.win (Single.raw q A)
  have cost : RawFast q C := freeze_raw s.win _ pq (raw_ready A pb pq pr ready)
  have one : RawOnce q C := raw_once_freeze q s.win _ (Single.raw_once A q)
  obtain ⟨j,le⟩ := pin_raw_ki C (fun _ ↦ 0) S hh q s.win
  refine ⟨_,pin_raw C (fun _ ↦ 0) j (Extra.poly _ _ pr (coins_poly pb pq)) cost,
    pin_once_raw C (fun _ ↦ 0) j one,good.freeze.pin j,fun z ↦ ?_⟩
  rw [Single.raw_ki A S hh q z (s.win z)]
  apply mul_le_mul_right
  have eq := raw_actor_cap A q s.win z
  specialize le z
  unfold rawKI at le
  unfold C at le
  rw [eq] at le
  exact le

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
