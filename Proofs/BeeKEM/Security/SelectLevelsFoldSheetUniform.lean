module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetZero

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (size : PolyBound (ceiling m q))

include pm pq room ok size

theorem flex_uniform (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S (ceiling m q)))
    (T : FlexCase P bits m q) :
    ∃ (d : Indices q (ceiling m q)) (j : Tokens m (expanded m q)) (c : TaggedSheet P bits m q (ceiling m q)) (ε : Nat → ℝ≥0∞),
      c.val.flags = sheet m (fun z ↦ (T.d z).2.2.1) d ∧
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T.player z k ≤
        ε z + (charge m q (ceiling m q) z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨d,j,c,ε,flags,mark,small,low⟩ := flex_gap (hh := hh) pm pq room ok size
    (Automatic.ceiling_pos m q) sec T
  refine ⟨d,j,c,ε,flags,mark,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.flex_eq S hh T.player]
  simpa only [magnitude,flex_ceiling,sub_zero] using low z k hk

theorem raw_uniform (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S (ceiling m q)))
    (out : ∀ c : PlainSheet P bits m q (ceiling m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S (ceiling m q) c))
    (A : RawCase P bits m q) :
    ∃ (d : Indices q (ceiling m q)) (j : Tokens m (expanded m q)) (c : PlainSheet P bits m q (ceiling m q)) (ε : Nat → ℝ≥0∞),
      c.val.flags = sheet m (fun z ↦ (A.d z).2.2.1) d ∧
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A.player q z k ≤
        ε z + (charge m q (ceiling m q) z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨d,j,c,ε,flags,mark,small,low⟩ := raw_gap (hh := hh) pm pq room ok size
    (Automatic.ceiling_pos m q) sec out A
  refine ⟨d,j,c,ε,flags,mark,small,fun z k hk ↦ ?_⟩
  rw [Phase.Private.raw_eq S hh A.player]
  simpa only [magnitude,raw_ceiling,sub_zero] using low z k hk

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
