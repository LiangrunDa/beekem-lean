module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreLibrary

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

namespace Library

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (D : Library m q)

variable (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_split (z k : Nat) :
    totalFlex hh S T.player z k =
      flexEvent hh S T (D.missed T.d) z (clipped q z k) +
      flexEvent hh S T (D.kept T.d) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flex_tail_zero,flexTail,Wallet.tailRate_zero,D.union]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    _ _ (D.apart T.d z _)

theorem raw_split (z k : Nat) :
    totalRaw m q h hh S A.player z k =
      rawEvent hh S A (D.missed A.d) z (clipped q z k) +
      rawEvent hh S A (D.kept A.d) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [raw_tail_zero,rawTail,Wallet.tailRate_zero,D.union]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (D.apart A.d z _)

include pm pq room ok

theorem flex_loss (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S)) :
    ∃ (r : Pinned.Choice (D.groups pm pq)) (j : Tokens m (expanded m q))
      (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      c.flags = (fun z ↦ (D.split T.d pm pq).table z (r z)) ∧
      FlexMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k →
        ENNReal.ofReal |totalFlex hh S T.player z k -
          flexEvent hh S T (D.missed T.d) z (clipped q z k)| ≤
        ε z + ((D.split T.d pm pq).factor z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.C.player z 1 := by
  obtain ⟨r,j,c,ε,flags,mark,small,low⟩ :=
    (D.split T.d pm pq).flex_bound (hh := hh) pm pq room ok sec T
  refine ⟨r,j,c,ε,flags,mark,small,fun z k hk ↦ ?_⟩
  rw [D.flex_split T,add_sub_cancel_left,← D.selected T.d pm pq]
  exact low z k hk

theorem raw_loss (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c)) :
    ∃ (r : Pinned.Choice (D.groups pm pq)) (j : Tokens m (expanded m q))
      (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      c.flags = (fun z ↦ (D.split A.d pm pq).table z (r z)) ∧
      RawMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k →
        ENNReal.ofReal |totalRaw m q h hh S A.player z k -
          rawEvent hh S A (D.missed A.d) z (clipped q z k)| ≤
        ε z + ((D.split A.d pm pq).factor z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.C.player (expanded m q) z 1 := by
  obtain ⟨r,j,c,ε,flags,mark,small,low⟩ :=
    (D.split A.d pm pq).raw_bound (hh := hh) pm pq room ok sec out A
  refine ⟨r,j,c,ε,flags,mark,small,fun z k hk ↦ ?_⟩
  rw [D.raw_split A,add_sub_cancel_left,← D.selected A.d pm pq]
  exact low z k hk

end Library

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
