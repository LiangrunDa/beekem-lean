module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchRate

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

namespace Matching

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pc : PolyBound (count m q))

include pm pq room ok pc

theorem flex_player (sec : WithRegistration S (expanded m q) reveal (Restricted.tagged pm (Forecast.poly pm pq) S Fixed))
    (T : FlexCase P bits m q) :
    ∃ (j : Tokens m (expanded m q)) (c : Restricted.TaggedSet P bits m (expanded m q) Fixed)
      (ε : Nat → ℝ≥0∞),
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T.player z k ≤
        ε z + (fee m q z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let D := directory pc
  obtain ⟨r,j,c,ε,_,mark,small,low⟩ := Restricted.flex_split (hh := hh) pm pq room ok
    sec T (D.split T.d pm pq) (fixed pc pm pq T.d)
  refine ⟨j,c,ε,mark,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.flex_eq,magnitude,D.flex_split,flex_empty pc,zero_add,← D.selected T.d pm pq]
  exact low z k hk

theorem raw_player (sec : WithRegistration S (expanded m q) reveal (Restricted.plain pm (Forecast.poly pm pq) S Fixed))
    (out : ∀ a : Restricted.PlainSet P bits m (expanded m q) Fixed, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Restricted.root pm (Forecast.poly pm pq) S Fixed a))
    (A : RawCase P bits m q) :
    ∃ (j : Tokens m (expanded m q)) (c : Restricted.PlainSet P bits m (expanded m q) Fixed)
      (ε : Nat → ℝ≥0∞),
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A.player q z k ≤
        ε z + (fee m q z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let D := directory pc
  obtain ⟨r,j,c,ε,_,mark,small,low⟩ := Restricted.raw_split (hh := hh) pm pq room ok
    sec out A (D.split A.d pm pq) (fixed pc pm pq A.d)
  refine ⟨j,c,ε,mark,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.raw_eq,magnitude,D.raw_split,raw_empty pc,zero_add,← D.selected A.d pm pq]
  exact low z k hk

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
