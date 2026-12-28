module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetPeak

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

variable (pL : PolyBound L) (pos : ∀ z, 0 < L z)

open Immediate (Tests Paid)

include pm pq room pL

theorem flex_row (w : Schedule q) (d : Indices q L) (T : FlexCase P bits m q) :
    ∃ B : Tagged P bits m (expanded m q) (Immediate.States P bits m T.σ) (fun _ ↦ 0),
      Flex (sheet m (fun z ↦ (T.d z).2.2.1) d) B ∧ FlexFast B ∧
      ∀ z, ENNReal.ofReal |Separation.flexRows hh S T.d T.player z (w.win z) (d z)| =
        flexKI S (Varying.positive (expanded m q)) B z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let rule := fun z ↦ FilterBook.rule (m z) (T.d z).2.2.1 (d z)
  let test : Tests m := fun z ↦ FilterBook.test (m := m z) (T.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q test := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  refine ⟨Immediate.tagged S.fill w rule test T.player,?_,
    Immediate.flex_fast S.fill w rule test pm pq paid T.fast,fun z ↦ ?_⟩
  · intro z n ids
    rw [Immediate.flex_player]
    exact (Instant.fixed _ _ _ _ _).ordered
  rw [Phase.Private.flex_eq,magnitude,Immediate.flex_same w rule test
    (Separation.tagged S.fill w T.d d T.player) (fun y ↦ Separation.flex_player S.fill w T.d d 0 y),
    Separation.flex_total hh S room w T.d d T.before]

theorem raw_row (w : Schedule q) (d : Indices q L) (A : RawCase P bits m q) :
    ∃ B : Phase.Private.Original P bits m (Immediate.States P bits m A.σ) (fun _ ↦ 0),
      Raw (sheet m (fun z ↦ (A.d z).2.2.1) d) (expanded m q) B ∧ RawFast (expanded m q) B ∧
      ∀ z, ENNReal.ofReal |Separation.rawRows hh S A.d A.player z (w.win z) (d z)| =
        rawKI S (Varying.positive (expanded m q)) B (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let rule := fun z ↦ FilterBook.rule (m z) (A.d z).2.2.1 (d z)
  let test : Tests m := fun z ↦ FilterBook.test (m := m z) (A.d z).2.2.1 (w.win z) (d z)
  have paid : Paid q test := ⟨_,FilterBook.fee_poly pm pq pL,fun z ↦ FilterBook.priced _ _ _⟩
  refine ⟨Immediate.original S.fill w rule test A.player,?_,
    Immediate.raw_fast S.fill w rule test pm pq paid A.fast,fun z ↦ ?_⟩
  · intro z n
    rw [Immediate.raw_player]
    exact (Instant.fixed _ _ _ _ _).ordered
  rw [Phase.Private.raw_eq,magnitude,Immediate.raw_same w rule test
    (Separation.original S.fill w A.d d A.player) (fun y ↦ Separation.raw_player S.fill w A.d d 0 y),
    Separation.raw_total hh S room w A.d d A.before]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
