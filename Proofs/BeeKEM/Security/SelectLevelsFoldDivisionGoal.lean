module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionCross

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

open Folded
open Padded.Direct.Multiple (FlexTest RawTest)
variable (pL : PolyBound L) (ph : PolyBound h) (small : Negligible S.honestError)
    {other : Bool}
include room ok

theorem flex_prices (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S)) :
    FlexPass hh S (CountTests.condition pm pq (CountTests.table m q L)) := by
  obtain ⟨sparse,rest⟩ := CountTests.flex_rest (hh := hh) pm pq room ok pL sec
    (CountTests.bounded m q L)
  exact flex_covered pm pq room sparse rest

theorem flex_padded (aux : WithRegistration S (expanded m q) other (Padded.valid_flex pm pq S)) (B : Library m q) :
    FlexPass hh S (Padded.Direct.Multiple.checkAll pm pq B) :=
  Padded.Direct.Multiple.flex_covered pm pq room ok aux B

theorem flex_difference (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (aux : WithRegistration S (expanded m q) other (Padded.valid_flex pm pq S)) (B : Library m q)
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T
        (Many.someSlot (meet (CountTests.residual m q L) (unavailable B))) z (clipped q z k)) :=
  FlexPass.difference pm pq ok.bits (flex_prices pm pq room ok pL sec)
    (flex_padded pm pq room ok aux B) (prices pm pq L) (padded pm pq B) pr fast

include ph small in
theorem flex_intersection (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (aux : WithRegistration S (expanded m q) other (Padded.valid_flex pm pq S)) (B : Library m q) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r →
      FlexTest hh S (meet (CountTests.residual m q L) (unavailable B)) r :=
  FlexPass.intersection pm pq room ok.bits ph small (flex_prices pm pq room ok pL sec)
    (flex_padded pm pq room ok aux B) (prices pm pq L) (padded pm pq B)

theorem raw_prices (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J)) :
    RawPass hh S (CountTests.condition pm pq (CountTests.table m q L)) := by
  obtain ⟨sparse,rest⟩ := CountTests.raw_rest (hh := hh) pm pq room ok pL sec out
    (CountTests.bounded m q L)
  exact raw_covered pm pq room sparse rest

theorem raw_padded (aux : WithRegistration S (expanded m q) other (Padded.valid_raw pm pq S))
    (root : ∀ J : Padded.CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Padded.valid_root pm pq S J)) (B : Library m q) :
    RawPass hh S (Padded.Direct.Multiple.checkAll pm pq B) :=
  Padded.Direct.Multiple.raw_covered pm pq room ok aux root B

theorem raw_difference (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (aux : WithRegistration S (expanded m q) other (Padded.valid_raw pm pq S))
    (root : ∀ J : Padded.CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Padded.valid_root pm pq S J)) (B : Library m q)
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q
        (Many.someSlot (meet (CountTests.residual m q L) (unavailable B))) z (clipped q z k)) :=
  RawPass.difference pm pq ok.bits (raw_prices pm pq room ok pL sec out)
    (raw_padded pm pq room ok aux root B) (prices pm pq L) (padded pm pq B) pr fast

include ph small in
theorem raw_intersection (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (aux : WithRegistration S (expanded m q) other (Padded.valid_raw pm pq S))
    (root : ∀ J : Padded.CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (Padded.valid_root pm pq S J)) (B : Library m q) :
    RawAll hh S m q ↔ ∀ r, PolyBound r →
      RawTest hh S (meet (CountTests.residual m q L) (unavailable B)) r :=
  RawPass.intersection pm pq room ok.bits ph small (raw_prices pm pq room ok pL sec out)
    (raw_padded pm pq room ok aux root B) (prices pm pq L) (padded pm pq B)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
