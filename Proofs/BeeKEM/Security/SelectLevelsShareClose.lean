module

public import Proofs.BeeKEM.Security.SelectLevelsShareRemove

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

open Attention (SlowClose plusLate)
variable (G : Grouping m q)

section
variable (T : FlexCase P bits m q) (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (flexOwnerTests pm pq (Spot.always m q) G hh S T j))
include sparse tests

theorem flex_owner_base :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (Spot.base T.d) z (clipped q z k)) := by
  let C := Share.directory (flexLaw hh S T) T.d 0
  let u := Share.inspect (flexLaw hh S T) T.d 0 (Spot.always m q)
  let H := Share.groups pm pq (flexLaw hh S T) T.d G 0
  let gate := Spot.pool T.d H (flexScore hh S T) C u false
  have base := flex_spot_close (hh := hh) pm pq room ok C gate T sparse false
    (tests (0,false,false))
  rwa [Spot.base_eq] at base

theorem flex_owner_close :
    SlowClose q (totalFlex hh S T.player)
      (fun R ↦ flexPair hh S T (Share.tail (flexLaw hh S T) T.d R)) := by
  have control := flex_controlled pm pq room ok (Spot.always m q) G T
    (Spot.reads_all T.d) sparse tests
  obtain ⟨U,rise,all⟩ := control.slow
  have split (R : Nat → Nat) (z k : Nat) (pos : 1 ≤ k) :
      flexEvent hh S T (plusLate T.d (Share.tail (flexLaw hh S T) T.d R)) z k =
        flexPair hh S T (Share.tail (flexLaw hh S T) T.d R) z k :=
    (flex_additive hh S T z k).2 _ _ fun _ yes ↦ Attention.disjoint pos yes.1
  have balance : SlowClose q (totalFlex hh S T.player) (fun R ↦
      flexEvent hh S T (plusLate T.d (Share.tail (flexLaw hh S T) T.d R))) := by
    refine ⟨U,rise,fun R grow le ↦ ?_⟩
    have drop := Share.remove (flex_additive hh S T) (all R grow le)
      (Share.top_sub (flexLaw hh S T) T.d R)
    exact close_trans (close_trans (flex_owner_base pm pq room ok G T sparse tests) drop)
      ((Share.minus_top (flexLaw hh S T) T.d R).flex_active pm pq room sparse T)
  exact balance.congr split

end

section
variable (A : RawCase P bits m q) (sparse : ActiveSparse S)
    (tests : ∀ j, Checks S q (rawOwnerTests pm pq (Spot.always m q) G hh S A j))
    (extra : ∀ j, RandomBits.Unary.Root S.S S.T q S.e (ownerRoot pm pq (Spot.always m q) G hh S A j))
include sparse tests extra

theorem raw_owner_base :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (Spot.base A.d) z (clipped q z k)) := by
  let C := Share.directory (rawLaw hh S A) A.d 0
  let u := Share.inspect (rawLaw hh S A) A.d 0 (Spot.always m q)
  let H := Share.groups pm pq (rawLaw hh S A) A.d G 0
  let gate := Spot.pool A.d H (rawScore hh S A) C u false
  have base := raw_spot_close (hh := hh) pm pq room ok C gate A sparse false
    (tests (0,false,false)) (extra (0,false,false))
  rwa [Spot.base_eq] at base

theorem raw_owner_close :
    SlowClose q (totalRaw m q h hh S A.player)
      (fun R ↦ rawPair hh S A (Share.tail (rawLaw hh S A) A.d R)) := by
  have control := raw_controlled pm pq room ok (Spot.always m q) G A
    (Spot.reads_all A.d) sparse tests extra
  obtain ⟨U,rise,all⟩ := control.slow
  have split (R : Nat → Nat) (z k : Nat) (pos : 1 ≤ k) :
      rawEvent hh S A (plusLate A.d (Share.tail (rawLaw hh S A) A.d R)) z k =
        rawPair hh S A (Share.tail (rawLaw hh S A) A.d R) z k :=
    (raw_additive hh S A z k).2 _ _ fun _ yes ↦ Attention.disjoint pos yes.1
  have balance : SlowClose q (totalRaw m q h hh S A.player) (fun R ↦
      rawEvent hh S A (plusLate A.d (Share.tail (rawLaw hh S A) A.d R))) := by
    refine ⟨U,rise,fun R grow le ↦ ?_⟩
    have drop := Share.remove (raw_additive hh S A) (all R grow le)
      (Share.top_sub (rawLaw hh S A) A.d R)
    exact close_trans (close_trans (raw_owner_base pm pq room ok G A sparse tests extra) drop)
      ((Share.minus_top (rawLaw hh S A) A.d R).raw_active pm pq room sparse A)
  exact balance.congr split

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
