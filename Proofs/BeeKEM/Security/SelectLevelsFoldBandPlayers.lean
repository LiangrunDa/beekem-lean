module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandEvents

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

open Subview (bandQuota)

variable (w n : Nat)
include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_bands (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S T))
    (all : flexSupports hh S T (boundedBands T.d w n)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (overdue T.d)) :=
  flex_between pm pq (seats_poly pq (bandQuota w n)) room ok T secure
    (between_bands T.d w n) (small_on (flex_mass_zero hh S T all))

theorem flex_clear_bands (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S T))
    (all : flexSupports hh S T (clearBands T.d w n)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq (bandQuota w n)) room ok T secure
    (bands_safe T.d w n) all

theorem flex_pair_batches (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq w) (Spot.always m q) S T))
    (all : flexSupports hh S T (pairedBands T.d w)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  flex_between pm pq (seats_poly pq w) room ok T secure
    (between_pairs T.d w) (small_on (flex_mass_zero hh S T all))

theorem flex_clear_pair_batches (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq w) (Spot.always m q) S T))
    (all : flexSupports hh S T (clearPairs T.d w)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq w) room ok T secure
    (pairs_safe T.d w) all

end

section
variable (A : RawCase P bits m q)

theorem raw_bands (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S A))
    (all : rawSupports hh S A (boundedBands A.d w n)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (overdue A.d)) :=
  raw_between pm pq (seats_poly pq (bandQuota w n)) room ok A secure out
    (between_bands A.d w n) (small_on (raw_mass_zero hh S A all))

theorem raw_clear_bands (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq (bandQuota w n)) (Spot.always m q) S A))
    (all : rawSupports hh S A (clearBands A.d w n)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq (bandQuota w n)) room ok A secure out
    (bands_safe A.d w n) all

theorem raw_pair_batches (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq w) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq w) (Spot.always m q) S A))
    (all : rawSupports hh S A (pairedBands A.d w)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  raw_between pm pq (seats_poly pq w) room ok A secure out
    (between_pairs A.d w) (small_on (raw_mass_zero hh S A all))

theorem raw_clear_pair_batches (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq w) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq w) (Spot.always m q) S A))
    (all : rawSupports hh S A (clearPairs A.d w)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq w) room ok A secure out
    (pairs_safe A.d w) all

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
