module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackMeet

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits) (pr : PolyBound r)

include pm pq pb

theorem flex_local (pass : FlexPass hh S D) (inc : Includes D v)
    (test : FlexTarget hh S (meet u v)) (C : FlexCase P bits m q)
    (hits : FlexFixed hh S u s C.player) :
    Negligible (fun z ↦ flexKI S hh C.player z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,small,le⟩ := flex_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have yes := flex_meet pq hits inc
  have low := test (Pinned.selectFlex pq s (gate D pq) C) s yes
  refine (small.add low).mono fun z ↦ ?_
  have bound := le z _ (s.pos z)
  simp only [magnitude,show clipped q z (s.win z) = s.win z from min_eq_left (s.cap z)] at bound
  rw [Phase.Private.flex_eq]
  refine (Cutoff.plus bound).trans (add_le_add le_rfl ?_)
  rw [magnitude,← yes.rate]
  exact le_of_eq (by rw [Pinned.selectFlex]; dsimp only; rw [flex_gated])

include pr in
theorem flex_along (pass : FlexPass hh S D) (inc : Includes D v)
    (test : FlexTarget hh S (meet (image u) v)) (ready : FlexFast T)
    (good : FlexRuns hh S u s T) :
    Negligible (fun z ↦ flexKI S hh T z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨C,hits,le⟩ := flex_target S hh pb pm pq pr ready good
  exact ((flex_local pm pq pb pass inc test C hits).mul_poly (Target.factor_poly pm pq)).mono le

theorem raw_local (pass : RawPass hh S D) (inc : Includes D v)
    (test : RawTarget hh S (meet u v)) (C : RawCase P bits m q)
    (hits : RawFixed hh S u s C.player) :
    Negligible (fun z ↦ rawKI S hh C.player q z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,small,le⟩ := raw_transfer pm pq (PolyBound.const 0) pb D pass C.fast
  have yes := raw_meet pq hits inc
  have low := test (Pinned.selectRaw pq s (gate D pq) C) s yes
  refine (small.add low).mono fun z ↦ ?_
  have bound := le z _ (s.pos z)
  simp only [magnitude,show clipped q z (s.win z) = s.win z from min_eq_left (s.cap z)] at bound
  rw [Phase.Private.raw_eq]
  refine (Cutoff.plus bound).trans (add_le_add le_rfl ?_)
  rw [magnitude,← yes.rate]
  exact le_of_eq (by rw [Pinned.selectRaw]; dsimp only; rw [raw_gated])

include pr in
theorem raw_along (pass : RawPass hh S D) (inc : Includes D v)
    (test : RawTarget hh S (meet (image u) v)) (ready : RawFast q A)
    (good : RawRuns hh S u s A) :
    Negligible (fun z ↦ rawKI S hh A q z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨C,hits,le⟩ := raw_target S hh pb pm pq pr ready good
  exact ((raw_local pm pq pb pass inc test C hits).mul_poly (Target.factor_poly pm pq)).mono le

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
