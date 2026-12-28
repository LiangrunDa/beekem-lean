module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewSupport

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

variable (w : Nat)
include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_renewed (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq w) (Spot.always m q) S T))
    (all : flexSupports hh S T (renewed T.d w)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (cold T.d)) :=
  flex_between pm pq (seats_poly pq w) room ok T secure
    (between_renewed T.d w) (small_on (flex_mass_zero hh S T all))

theorem flex_bright (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq w) (Spot.always m q) S T))
    (all : flexSupports hh S T (bright T.d w)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq w) room ok T secure
    (renewal_paid T.d w) all

theorem flex_duo_cold (two : ∀ z, m z ≤ 1)
    (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (linear_poly pq) (Spot.always m q) S T))
    (all : flexSupports hh S T (mutualDuo T.d)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (cold T.d)) :=
  flex_between pm pq (linear_poly pq) room ok T secure
    (between_duo_renewed T.d two) (small_on (flex_mass_zero hh S T all))

end

section
variable (A : RawCase P bits m q)

theorem raw_renewed (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq w) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq w) (Spot.always m q) S A))
    (all : rawSupports hh S A (renewed A.d w)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (cold A.d)) :=
  raw_between pm pq (seats_poly pq w) room ok A secure out
    (between_renewed A.d w) (small_on (raw_mass_zero hh S A all))

theorem raw_bright (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq w) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq w) (Spot.always m q) S A))
    (all : rawSupports hh S A (bright A.d w)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq w) room ok A secure out
    (renewal_paid A.d w) all

theorem raw_duo_cold (two : ∀ z, m z ≤ 1)
    (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (linear_poly pq) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (linear_poly pq) (Spot.always m q) S A))
    (all : rawSupports hh S A (mutualDuo A.d)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (cold A.d)) :=
  raw_between pm pq (linear_poly pq) room ok A secure out
    (between_duo_renewed A.d two) (small_on (raw_mass_zero hh S A all))

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
