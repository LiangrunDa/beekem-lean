module

public import Proofs.BeeKEM.Security.SelectLevelsFoldClasses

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

namespace Classes

variable (W : Classes u)
include pq

theorem flex_largest (C : FlexCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.FlexYes hh S w u C.player) :
    ∃ (j : Pinned.Choice W.groups) (B : FlexCase P bits m q),
      B.d = C.d ∧ Many.Isolated.FlexYes hh S w (W.part j) B.player ∧
      ∀ z, magnitude (Many.flexGap hh S C.player (Cutoff.vote m)) z (w.win z) ≤
        (W.groups.size z : ℝ≥0∞) *
          magnitude (Many.flexGap hh S B.player (Cutoff.vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨j,le⟩ := W.division.largest C.d w (flexScore hh S C) (Family.flex_additive hh S C)
  let B := Pinned.selectFlex pq w (W.division.cell j C.d) C
  have selected : Many.Isolated.FlexYes hh S w (W.part j) B.player :=
    W.flex_yes (C := C) j pq yes
  refine ⟨j,B,rfl,selected,fun z ↦ ?_⟩
  have bound : flexKI S hh C.player z (w.win z) ≤ (W.groups.size z : ℝ≥0∞) *
      flexKI S hh B.player z (w.win z) := by
    rw [Division.flex_identity, Pinned.flex_rate]
    exact le z
  rw [Phase.Private.flex_eq, Phase.Private.flex_eq, magnitude, magnitude, yes.rate, selected.rate] at bound
  exact bound

theorem flex (tests : ∀ j, FlexTarget hh S (W.part j)) : FlexTarget hh S u := by
  intro C w yes
  obtain ⟨j,B,_,ok,le⟩ := W.flex_largest pq C w yes
  exact ((tests j B w ok).mul_poly W.groups.poly).mono le

theorem raw_largest (C : RawCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.RawYes hh S w u C.player) :
    ∃ (j : Pinned.Choice W.groups) (B : RawCase P bits m q),
      B.d = C.d ∧ Many.Isolated.RawYes hh S w (W.part j) B.player ∧
      ∀ z, magnitude (Many.rawGap hh S C.player q (Cutoff.vote m)) z (w.win z) ≤
        (W.groups.size z : ℝ≥0∞) *
          magnitude (Many.rawGap hh S B.player q (Cutoff.vote m)) z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨j,le⟩ := W.division.largest C.d w (rawScore hh S C) (Family.raw_additive hh S C)
  let B := Pinned.selectRaw pq w (W.division.cell j C.d) C
  have selected : Many.Isolated.RawYes hh S w (W.part j) B.player :=
    W.raw_yes (C := C) j pq yes
  refine ⟨j,B,rfl,selected,fun z ↦ ?_⟩
  have bound : rawKI S hh C.player q z (w.win z) ≤ (W.groups.size z : ℝ≥0∞) *
      rawKI S hh B.player q z (w.win z) := by
    rw [Division.raw_identity, Pinned.raw_rate]
    exact le z
  rw [Phase.Private.raw_eq, Phase.Private.raw_eq, magnitude, magnitude, yes.rate, selected.rate] at bound
  exact bound

theorem raw (tests : ∀ j, RawTarget hh S (W.part j)) : RawTarget hh S u := by
  intro C w yes
  obtain ⟨j,B,_,ok,le⟩ := W.raw_largest pq C w yes
  exact ((tests j B w ok).mul_poly W.groups.poly).mono le

end Classes

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
