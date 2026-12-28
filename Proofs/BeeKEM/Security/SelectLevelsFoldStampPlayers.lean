module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampBetween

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

include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_tracked (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq pl (Spot.always m q) S T))
    (all : flexSupports hh S T (tracked T.d L)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq pl room ok T secure (tracked_sub T.d L) all

theorem flex_one_tracked (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq r) (Spot.always m q) S T))
    (all : flexSupports hh S T (oneTracked T.d r)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq r) room ok T secure (one_sub T.d r) all

variable (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq pl (Spot.always m q) S T))
include secure

theorem flex_between {p e : PublicEvent m} (part : BetweenEvents q p (rest T.d L) e)
    (few : SmallOn bits (flexMass hh S T e)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T p) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  have close := close_trans (flex_close (hh := hh) pm pq pl room ok T sparse (tests ()))
    (part.flex_active pm pq room sparse T few)
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_obstruct (few : SmallOn bits (flexMass hh S T (obstruct T.d L))) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (initialHit T.d)) :=
  flex_between pm pq pl room ok T secure (between_initial T.d L) few

end

section
variable (A : RawCase P bits m q)

theorem raw_tracked (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
    (all : rawSupports hh S A (tracked A.d L)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq pl room ok A secure out (tracked_sub A.d L) all

theorem raw_one_tracked (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq r) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq r) (Spot.always m q) S A))
    (all : rawSupports hh S A (oneTracked A.d r)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq r) room ok A secure out (one_sub A.d r) all

variable (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq pl (Spot.always m q) S A))
include secure out

theorem raw_between {p e : PublicEvent m} (part : BetweenEvents q p (rest A.d L) e)
    (few : SmallOn bits (rawMass hh S A e)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A p) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  have close := close_trans (raw_close (hh := hh) pm pq pl room ok A sparse (tests ()) out)
    (part.raw_active pm pq room sparse A few)
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_obstruct (few : SmallOn bits (rawMass hh S A (obstruct A.d L))) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (initialHit A.d)) :=
  raw_between pm pq pl room ok A secure out (between_initial A.d L) few

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
