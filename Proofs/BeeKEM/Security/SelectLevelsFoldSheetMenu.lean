module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetClose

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev TaggedSheet (P : Nat → Suite) (bits m q L : Nat → Nat) :=
  { a : TaggedRun P bits m (expanded m q) // listed q L a.flags }

def taggedSheets (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (L : Nat → Nat)
    (a : TaggedSheet P bits m q L) :=
  (single a.val.flags (expanded m q)).flex (Spot.always m (expanded m q)) pm (Forecast.poly pm pq) S a.val.C

def FlexSheets (S : Setup P bits) (m q L : Nat → Nat) : Prop :=
  ∀ (a : TaggedSheet P bits m q L) (j : Tokens m (expanded m q)),
    FlexMarked (Varying.positive (expanded m q)) S a.val j →
      Negligible (fun z ↦ flexKI S (Varying.positive (expanded m q)) a.val.C.player z 1)

abbrev PlainSheet (P : Nat → Suite) (bits m q L : Nat → Nat) :=
  { a : PlainRun P bits m (expanded m q) // listed q L a.flags }

def plainSheets (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (L : Nat → Nat)
    (a : PlainSheet P bits m q L) :=
  (single a.val.flags (expanded m q)).raw (Spot.always m (expanded m q)) pm (Forecast.poly pm pq) S a.val.C

def RawSheets (S : Setup P bits) (m q L : Nat → Nat) : Prop :=
  ∀ (a : PlainSheet P bits m q L) (j : Tokens m (expanded m q)),
    RawMarked (Varying.positive (expanded m q)) S a.val j →
      Negligible (fun z ↦ rawKI S (Varying.positive (expanded m q)) a.val.C.player (expanded m q) z 1)

def sheetRoot (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (L : Nat → Nat)
    (a : PlainSheet P bits m q L) :=
  (single a.val.flags (expanded m q)).root (Spot.always m (expanded m q)) pm (Forecast.poly pm pq) S a.val.C

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (pq : PolyBound q) (ok : S.Fast)

include ok

theorem flex_sheet_bound (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S L))
    (a : TaggedSheet P bits m q L) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = a.val.flags ∧ c.val.C.d = a.val.C.d ∧
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z, flexKI S (Varying.positive (expanded m q)) a.val.C.player z 1 ≤
        ε z + (AncestorCheck.width (m z) (expanded m q z) : ℝ≥0∞) *
          flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  have near := flex_static (hh := Varying.positive (expanded m q)) pm (Forecast.poly pm pq)
    (Family.enough _) ok a.val a.property.static sparse (tests a)
  obtain ⟨ε,small,low⟩ := one_bound near
  obtain ⟨j,c,flags,target,mark,le⟩ := flex_extract (hh := Varying.positive (expanded m q))
    (S := S) pm (Forecast.poly pm pq) a.val
  refine ⟨j,⟨c,flags.symm ▸ a.property⟩,ε,flags,target,mark,small,fun z ↦ ?_⟩
  rw [Phase.Private.flex_eq S _ a.val.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

theorem raw_sheet_bound (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S L))
    (out : ∀ c : PlainSheet P bits m q L, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S L c))
    (a : PlainSheet P bits m q L) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = a.val.flags ∧ c.val.C.d = a.val.C.d ∧
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z, rawKI S (Varying.positive (expanded m q)) a.val.C.player (expanded m q) z 1 ≤
        ε z + (AncestorCheck.width (m z) (expanded m q z) : ℝ≥0∞) *
          rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := Folded.Threshold.checked ok.bits sec
  have near := raw_static (hh := Varying.positive (expanded m q)) pm (Forecast.poly pm pq)
    (Family.enough _) ok a.val a.property.static sparse (tests a) (out a)
  obtain ⟨ε,small,low⟩ := one_bound near
  obtain ⟨j,c,flags,target,mark,le⟩ := raw_extract (hh := Varying.positive (expanded m q))
    (S := S) pm (Forecast.poly pm pq) a.val
  refine ⟨j,⟨c,flags.symm ▸ a.property⟩,ε,flags,target,mark,small,fun z ↦ ?_⟩
  rw [Phase.Private.raw_eq S _ a.val.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
