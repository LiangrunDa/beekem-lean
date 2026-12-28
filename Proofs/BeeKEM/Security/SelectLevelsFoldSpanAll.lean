module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Subview (allowance)

variable (w r n : Nat) (ph : PolyBound h) (small : Negligible S.honestError)
include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_views (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq pl (Spot.always m q) S T))
    (all : flexSupports hh S T (affordableViews T.d L)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq pl room ok T secure (views_sub T.d L) all

theorem flex_narrow_views (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S T))
    (all : flexSupports hh S T (narrowViews T.d w r n)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq (allowance w r n)) room ok T secure
    (narrow_sub T.d w r n) all

include ph small

theorem flex_size_all (secure : WithRegistration S q reveal
    (flex pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S))
    (few : ∀ T : FlexCase P bits m q, SmallOn bits (flexMass hh S T (tooWide T.d w r n))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_between_all pm pq (seats_poly pq (allowance w r n)) room ok ph small secure
    (p := overdue) (e := fun d ↦ tooWide d w r n) (fun d ↦ between_size d w r n) few

theorem flex_views_all (secure : WithRegistration S q reveal
    (flex pm pq pl (Spot.always m q) S))
    (few : ∀ T : FlexCase P bits m q, SmallOn bits (flexMass hh S T (failedViews T.d L))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  flex_between_all pm pq pl room ok ph small secure
    (p := initialHit) (e := fun d ↦ failedViews d L) (fun d ↦ between_failed d L) few

end

section
variable (A : RawCase P bits m q)

theorem raw_views (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
    (all : rawSupports hh S A (affordableViews A.d L)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq pl room ok A secure out (views_sub A.d L) all

theorem raw_narrow_views (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S A))
    (all : rawSupports hh S A (narrowViews A.d w r n)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq (allowance w r n)) room ok A secure out
    (narrow_sub A.d w r n) all

include ph small

theorem raw_size_all (secure : WithRegistration S q reveal
    (raw pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (allowance w r n)) (Spot.always m q) S A))
    (few : ∀ A : RawCase P bits m q, SmallOn bits (rawMass hh S A (tooWide A.d w r n))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_between_all pm pq (seats_poly pq (allowance w r n)) room ok ph small secure out
    (p := overdue) (e := fun d ↦ tooWide d w r n) (fun d ↦ between_size d w r n) few

theorem raw_views_all (secure : WithRegistration S q reveal
    (raw pm pq pl (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
    (few : ∀ A : RawCase P bits m q, SmallOn bits (rawMass hh S A (failedViews A.d L))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  raw_between_all pm pq pl room ok ph small secure out
    (p := initialHit) (e := fun d ↦ failedViews d L) (fun d ↦ between_failed d L) few

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
