module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsLibrary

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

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
      flexEvent hh S T (missed D T.d) z (clipped q z k) +
      flexEvent hh S T (kept D T.d) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flex_tail_zero,flexTail,Wallet.tailRate_zero,union D]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    _ _ (apart D T.d z _)

theorem raw_split (z k : Nat) :
    totalRaw m q h hh S A.player z k =
      rawEvent hh S A (missed D A.d) z (clipped q z k) +
      rawEvent hh S A (kept D A.d) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [raw_tail_zero,rawTail,Wallet.tailRate_zero,union D]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (apart D A.d z _)

include room ok

theorem flex_close (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (missed D T.d) z (clipped q z k)) := by
  have low := Verified.flex (hh := hh) pm pq room ok sec T _ (verified D T.d pm pq)
  rw [selected] at low
  unfold Residual.Close
  refine low.mono fun z k _ ↦ ?_
  simp only [magnitude,flex_split D T,add_sub_cancel_left,le_refl]

theorem raw_close (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (missed D A.d) z (clipped q z k)) := by
  have low := Verified.raw (hh := hh) pm pq room ok sec out A _ (verified D A.d pm pq)
  rw [selected] at low
  unfold Residual.Close
  refine low.mono fun z k _ ↦ ?_
  simp only [magnitude,raw_split D A,add_sub_cancel_left,le_refl]

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
