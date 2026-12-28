module

public import Proofs.BeeKEM.Security.SelectLevelsSpotArray

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

variable (C : References m q) (u : Spot.Test m q) (G : Grouping m q)

section
variable (T : FlexCase P bits m q)

noncomputable def flexScore (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) :
    Spot.Score m :=
  fun z k ↦ Replay.localGap (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)

omit pm pq room ok in
theorem flex_additive (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : FlexCase P bits m q) (z k : Nat) :
    Spot.Additive (flexScore hh S T z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.additive_gap (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)

noncomputable def flexPool (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : FlexCase P bits m q) (pair : Bool × Bool) :=
  flexSpot pq C (Spot.pool T.d G (flexScore hh S T) C u pair.1) S T pair.2

theorem flex_pool_small (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (flexPool pq C u G hh S T j)) :
    WindowSmall q (Spot.variation T.d (Spot.piece T.d C u) G (flexScore hh S T)) := by
  refine Spot.variation_small T.d G _ C u (flex_additive hh S T) (fun b ↦ ?_)
  exact flex_spot_small (hh := hh) pm pq room ok C (Spot.pool T.d G (flexScore hh S T) C u b)
    T sparse (fun flag ↦ tests (b,flag))

theorem flex_pool (secure : WithRegistration S q reveal (flexPool pq C u G hh S T)) :
    WindowSmall q (Spot.variation T.d (Spot.piece T.d C u) G (flexScore hh S T)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact flex_pool_small pm pq room ok C u G T sparse (Checks.of_core core)

end

section
variable (A : RawCase P bits m q)

noncomputable def rawScore (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) :
    Spot.Score m :=
  fun z k ↦ Replay.localGap (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)

omit pm pq room ok in
theorem raw_additive (hh : ∀ z, 0 < h z) (S : Setup P bits) (A : RawCase P bits m q) (z k : Nat) :
    Spot.Additive (rawScore hh S A z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.additive_gap (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)

noncomputable def rawPool (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (pair : Bool × Bool) :=
  rawSpot pq C (Spot.pool A.d G (rawScore hh S A) C u pair.1) S A pair.2

noncomputable def poolRoot (pq : PolyBound q) (C : References m q) (u : Spot.Test m q)
    (G : Grouping m q) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : RawCase P bits m q) (pair : Bool × Bool) :=
  spotRoot pq C (Spot.pool A.d G (rawScore hh S A) C u pair.1) S A pair.2

theorem raw_pool_small (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (rawPool pq C u G hh S A j))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (poolRoot pq C u G hh S A j)) :
    WindowSmall q (Spot.variation A.d (Spot.piece A.d C u) G (rawScore hh S A)) := by
  refine Spot.variation_small A.d G _ C u (raw_additive hh S A) (fun b ↦ ?_)
  exact raw_spot_small (hh := hh) pm pq room ok C (Spot.pool A.d G (rawScore hh S A) C u b)
    A sparse (fun flag ↦ tests (b,flag)) (fun flag ↦ extra (b,flag))

theorem raw_pool (secure : WithRegistration S q reveal (rawPool pq C u G hh S A))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (poolRoot pq C u G hh S A j)) :
    WindowSmall q (Spot.variation A.d (Spot.piece A.d C u) G (rawScore hh S A)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact raw_pool_small pm pq room ok C u G A sparse (Checks.of_core core) extra

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
