module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetMenu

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

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (pq : PolyBound q) (ok : S.Fast)

variable {p : Flags m}

include ok

theorem flex_sheet_reduce (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S L))
    {T : Tagged P bits m (expanded m q) σ r}
    (pr : PolyBound r) (mem : listed q L p) (ord : Flex p T) (fee : FlexFast T) :
    ∃ (j : Tokens m (expanded m q)) (c : TaggedSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = p ∧ FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z, flexKI S (Varying.positive (expanded m q)) T z 1 ≤
        ε z + (loss m (expanded m q) z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have bigger := Forecast.poly pm pq
  obtain ⟨B,rule,le⟩ :=
    ord.target (S := S) (hh := Varying.positive (expanded m q)) ok.bits pm bigger pr 1 fee
  obtain ⟨j,c,ε,flags,_,mark,small,low⟩ :=
    flex_sheet_bound pm pq ok sec ⟨⟨p,B,rule⟩,mem⟩
  refine ⟨j,c,_,flags,mark,small.mul_poly (Target.factor_poly pm bigger),fun z ↦ ?_⟩
  rw [loss,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

theorem raw_sheet_reduce (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S L))
    (out : ∀ c : PlainSheet P bits m q L, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S L c))
    {A : Phase.Private.Original P bits m σ r}
    (pr : PolyBound r) (mem : listed q L p) (ord : Raw p (expanded m q) A) (fee : RawFast (expanded m q) A) :
    ∃ (j : Tokens m (expanded m q)) (c : PlainSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = p ∧ RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z, rawKI S (Varying.positive (expanded m q)) A (expanded m q) z 1 ≤
        ε z + (loss m (expanded m q) z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have bigger := Forecast.poly pm pq
  obtain ⟨B,rule,le⟩ :=
    ord.target (S := S) (hh := Varying.positive (expanded m q)) ok.bits pm bigger pr 1 fee
  obtain ⟨j,c,ε,flags,_,mark,small,low⟩ :=
    raw_sheet_bound pm pq ok sec out ⟨⟨p,B,rule⟩,mem⟩
  refine ⟨j,c,_,flags,mark,small.mul_poly (Target.factor_poly pm bigger),fun z ↦ ?_⟩
  rw [loss,Nat.cast_mul,mul_assoc,← mul_add]
  exact (le z).trans (mul_le_mul_right (low z) _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
