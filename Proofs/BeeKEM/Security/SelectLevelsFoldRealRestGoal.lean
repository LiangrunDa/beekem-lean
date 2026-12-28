module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestDenied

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

namespace CountTests

open Phase.Private.Window
open Folded
open OperationTrace (middle)
open Native
open Cuts (Full price)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pL : PolyBound L) (few : PolyBound (limit q))
    (ph : PolyBound h) (small : Negligible S.honestError)
include room ok

theorem flex_difference (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (residual m q L)) z (clipped q z k)) := by
  rw [← failure_eq]
  exact flex_close pm pq room ok pL sec (bounded m q L) pr fast

theorem flex_short_difference (sec : WithRegistration S q reveal
    (Threshold.flex pm pq few (Spot.always m q) S))
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (denied m q)) z (clipped q z k)) := by
  rw [← short_eq]
  exact flex_difference pm pq room ok few sec pr fast

include ph small in
theorem flex_residual (sec : WithRegistration S q reveal
    (Threshold.flex pm pq pL (Spot.always m q) S)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (residual m q L) r :=
  flex_all pm pq room ok pL ph small sec (bounded m q L) (by
    rw [failure_eq]
    exact fun _ _ _ _ ↦ id)

include ph small in
theorem flex_short (sec : WithRegistration S q reveal
    (Threshold.flex pm pq few (Spot.always m q) S)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (denied m q) r := by
  rw [← short_eq]
  exact flex_residual pm pq room ok few ph small sec

theorem raw_difference (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (residual m q L)) z (clipped q z k)) := by
  rw [← failure_eq]
  exact raw_close pm pq room ok pL sec out (bounded m q L) pr fast

theorem raw_short_difference (sec : WithRegistration S q reveal
    (Threshold.raw pm pq few (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq few (Spot.always m q) S J))
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (denied m q)) z (clipped q z k)) := by
  rw [← short_eq]
  exact raw_difference pm pq room ok few sec out pr fast

include ph small in
theorem raw_residual (sec : WithRegistration S q reveal
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (residual m q L) r :=
  raw_all pm pq room ok pL ph small sec out (bounded m q L) (by
    rw [failure_eq]
    exact fun _ _ _ _ ↦ id)

include ph small in
theorem raw_short (sec : WithRegistration S q reveal
    (Threshold.raw pm pq few (Spot.always m q) S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq few (Spot.always m q) S J)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (denied m q) r := by
  rw [← short_eq]
  exact raw_residual pm pq room ok few ph small sec out

end CountTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
