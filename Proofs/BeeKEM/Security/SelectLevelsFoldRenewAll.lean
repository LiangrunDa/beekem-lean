module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewPlayers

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
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (w : Nat) (pl : PolyBound L) (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

theorem flex_renewal_all (secure : WithRegistration S q reveal
    (flex pm pq pl (Spot.always m q) S))
    (few : ∀ T : FlexCase P bits m q,
      SmallOn bits (flexMass hh S T (renewFailure T.d L))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (cold T.d)) :=
  flex_between_all pm pq pl room ok ph small secure
    (p := cold) (e := fun d ↦ renewFailure d L)
    (fun d ↦ between_renewal d L) few

theorem flex_renewed_all (secure : WithRegistration S q reveal
    (flex pm pq (seats_poly pq w) (Spot.always m q) S))
    (few : ∀ T : FlexCase P bits m q,
      SmallOn bits (flexMass hh S T (exceptFor (renewed T.d w)))) :
    FlexAll hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (cold T.d)) :=
  flex_between_all pm pq (seats_poly pq w) room ok ph small secure
    (p := cold) (e := fun d ↦ exceptFor (renewed d w))
    (fun d ↦ between_renewed d w) few

theorem raw_renewal_all (secure : WithRegistration S q reveal
    (raw pm pq pl (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
    (few : ∀ A : RawCase P bits m q,
      SmallOn bits (rawMass hh S A (renewFailure A.d L))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (cold A.d)) :=
  raw_between_all pm pq pl room ok ph small secure out
    (p := cold) (e := fun d ↦ renewFailure d L)
    (fun d ↦ between_renewal d L) few

theorem raw_renewed_all (secure : WithRegistration S q reveal
    (raw pm pq (seats_poly pq w) (Spot.always m q) S))
    (out : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq w) (Spot.always m q) S A))
    (few : ∀ A : RawCase P bits m q,
      SmallOn bits (rawMass hh S A (exceptFor (renewed A.d w)))) :
    RawAll hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (cold A.d)) :=
  raw_between_all pm pq (seats_poly pq w) room ok ph small secure out
    (p := cold) (e := fun d ↦ exceptFor (renewed d w))
    (fun d ↦ between_renewed d w) few

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
