module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoBudget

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

include room ok

section
variable (T : FlexCase P bits m q)

theorem flex_candidates (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq r) (Spot.always m q) S T))
    (all : flexSupports hh S T (boundedCandidates T.d r)) : UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq r) room ok T secure (candidates_sub T.d r) all

theorem flex_peers (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (seats_poly pq r) (Spot.always m q) S T))
    (all : flexSupports hh S T (boundedPeers T.d r)) : UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (seats_poly pq r) room ok T secure (peers_sub T.d r) all

theorem flex_paired (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (linear_poly pq) (Spot.always m q) S T))
    (all : flexSupports hh S T (paired T.d)) : UniformSmall (flexKI S hh T.player) :=
  flex_supported pm pq (linear_poly pq) room ok T secure (paired_sub T.d) all

theorem flex_duo (few : ∀ z, m z ≤ 1) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flex pm pq (linear_poly pq) (Spot.always m q) S T)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (pairHit T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  have close := close_trans (flex_close (hh := hh) pm pq (linear_poly pq) room ok T sparse (tests ()))
    ((duo_pair T.d few).flex_active pm pq room sparse T)
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

end

section
variable (A : RawCase P bits m q)

theorem raw_candidates (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq r) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq r) (Spot.always m q) S A))
    (all : rawSupports hh S A (boundedCandidates A.d r)) : UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq r) room ok A secure out (candidates_sub A.d r) all

theorem raw_peers (r : Nat) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (seats_poly pq r) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (seats_poly pq r) (Spot.always m q) S A))
    (all : rawSupports hh S A (boundedPeers A.d r)) : UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (seats_poly pq r) room ok A secure out (peers_sub A.d r) all

theorem raw_paired (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (linear_poly pq) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (linear_poly pq) (Spot.always m q) S A))
    (all : rawSupports hh S A (paired A.d)) : UniformSmall (rawKI S hh A.player q) :=
  raw_supported pm pq (linear_poly pq) room ok A secure out (paired_sub A.d) all

theorem raw_duo (few : ∀ z, m z ≤ 1) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ raw pm pq (linear_poly pq) (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (root pm pq (linear_poly pq) (Spot.always m q) S A)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (pairHit A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨sparse,tests⟩ := checked ok.bits secure
  have close := close_trans (raw_close (hh := hh) pm pq (linear_poly pq) room ok A sparse (tests ()) out)
    ((duo_pair A.d few).raw_active pm pq room sparse A)
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
