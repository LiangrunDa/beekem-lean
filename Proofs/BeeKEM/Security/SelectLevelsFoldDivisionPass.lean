module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionLargest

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexPass (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Condition m q) :=
  ∀ (C : FlexCase P bits m q) (s : Schedule q), FlexFixed D s C.player →
    Negligible (fun z ↦ flexKI S hh C.player z (s.win z))

include pq in
theorem Division.flex_largest (W : Division D) (C : FlexCase P bits m q) (s : Schedule q)
    (good : FlexFixed D s C.player) :
    ∃ (j : Pinned.Choice W.groups) (B : FlexCase P bits m q),
      B.d = C.d ∧ FlexFixed (W.part j) s B.player ∧
      ∀ z, flexKI S hh C.player z (s.win z) ≤
        (W.groups.size z : ℝ≥0∞) * flexKI S hh B.player z (s.win z) := by
  obtain ⟨j,le⟩ := W.largest C.d s (flexScore hh S C) (Family.flex_additive hh S C)
  refine ⟨j,selectFlex pq s (W.cell j C.d) C,rfl,W.flex_fixed j pq C good,fun z ↦ ?_⟩
  rw [Pinned.flex_rate,flex_identity]
  exact le z

include pq in
theorem Division.flex_pass (W : Division D) (ok : ∀ j, FlexPass hh S (W.part j)) :
    FlexPass hh S D := by
  intro C s good
  obtain ⟨j,B,_,fixed,le⟩ := W.flex_largest pq (S := S) (hh := hh) C s good
  exact ((ok j B s fixed).mul_poly W.groups.poly).mono le

def RawPass (hh : ∀ z, 0 < h z) (S : Setup P bits) (D : Condition m q) :=
  ∀ (C : RawCase P bits m q) (s : Schedule q), RawFixed D s C.player →
    Negligible (fun z ↦ rawKI S hh C.player q z (s.win z))

include pq in
theorem Division.raw_largest (W : Division D) (C : RawCase P bits m q) (s : Schedule q)
    (good : RawFixed D s C.player) :
    ∃ (j : Pinned.Choice W.groups) (B : RawCase P bits m q),
      B.d = C.d ∧ RawFixed (W.part j) s B.player ∧
      ∀ z, rawKI S hh C.player q z (s.win z) ≤
        (W.groups.size z : ℝ≥0∞) * rawKI S hh B.player q z (s.win z) := by
  obtain ⟨j,le⟩ := W.largest C.d s (rawScore hh S C) (Family.raw_additive hh S C)
  refine ⟨j,selectRaw pq s (W.cell j C.d) C,rfl,W.raw_fixed j pq C good,fun z ↦ ?_⟩
  rw [Pinned.raw_rate,raw_identity]
  exact le z

include pq in
theorem Division.raw_pass (W : Division D) (ok : ∀ j, RawPass hh S (W.part j)) :
    RawPass hh S D := by
  intro C s good
  obtain ⟨j,B,_,fixed,le⟩ := W.raw_largest pq (S := S) (hh := hh) C s good
  exact ((ok j B s fixed).mul_poly W.groups.poly).mono le

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
