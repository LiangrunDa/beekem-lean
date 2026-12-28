module

public import Proofs.BeeKEM.Security.SelectLevelsSpotClose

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

omit pm pq room ok in
theorem Spot.cancel {x : Amount} {y : Bool → Amount} {g : Amount}
    (close : ∀ b, Residual.Close x (fun z k ↦ y b z (clipped q z k)))
    (eq : ∀ z k, y false z k = y true z k + g z k) :
    WindowSmall q g := by
  have sub := close_trans (close false).symm (close true)
  unfold Residual.Close at sub
  refine (window_iff q _).mp (sub.mono fun z k _ ↦ ?_)
  simp only [magnitude,eq,add_sub_cancel_left,le_refl]

variable (C : References m q) (u : Spot.Test m q)

section
variable (T : FlexCase P bits m q)

omit pm pq room ok in
theorem flex_spot_split (z k : Nat) :
    flexEvent hh S T (Spot.rest T.d C u false) z k =
      flexEvent hh S T (Spot.rest T.d C u true) z k +
      flexEvent hh S T (Spot.piece T.d C u) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flexEvent,Spot.rest_false]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z) _ _ (Spot.apart T.d C u z k)

theorem flex_spot_small (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (flexSpot pq C u S T b)) :
    WindowSmall q (flexEvent hh S T (Spot.piece T.d C u)) :=
  Spot.cancel (x := totalFlex hh S T.player)
    (y := fun b ↦ flexEvent hh S T (Spot.rest T.d C u b))
    (fun b ↦ flex_spot_close pm pq room ok C u T sparse b (tests b))
    (flex_spot_split C u T)

theorem flex_spot (secure : WithRegistration S q reveal (flexSpot pq C u S T)) :
    WindowSmall q (flexEvent hh S T (Spot.piece T.d C u)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact flex_spot_small pm pq room ok C u T sparse (Checks.of_core core)

end

section
variable (A : RawCase P bits m q)

omit pm pq room ok in
theorem raw_spot_split (z k : Nat) :
    rawEvent hh S A (Spot.rest A.d C u false) z k =
      rawEvent hh S A (Spot.rest A.d C u true) z k +
      rawEvent hh S A (Spot.piece A.d C u) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [rawEvent,Spot.rest_false]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _ _ (Spot.apart A.d C u z k)

theorem raw_spot_small (sparse : ActiveSparse S)
    (tests : ∀ b, Checks S q (rawSpot pq C u S A b))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (spotRoot pq C u S A b)) :
    WindowSmall q (rawEvent hh S A (Spot.piece A.d C u)) :=
  Spot.cancel (x := totalRaw m q h hh S A.player)
    (y := fun b ↦ rawEvent hh S A (Spot.rest A.d C u b))
    (fun b ↦ raw_spot_close pm pq room ok C u A sparse b (tests b) (extra b))
    (raw_spot_split C u A)

theorem raw_spot (secure : WithRegistration S q reveal (rawSpot pq C u S A))
    (extra : ∀ b, RandomBits.Unary.Root S.S S.T q S.e (spotRoot pq C u S A b)) :
    WindowSmall q (rawEvent hh S A (Spot.piece A.d C u)) := by
  obtain ⟨core,sparse⟩ := (withRegistration_iff ok.bits).mp secure
  exact raw_spot_small pm pq room ok C u A sparse (Checks.of_core core) extra

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
