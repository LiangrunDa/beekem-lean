module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Varying (height poly_height)
open Registration

namespace Slice

variable {d : Target.Selectors m q} {p w : PublicEvent m} {u v : Spot.Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

    (sparse : ActiveSparse S)

variable (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_split (z k : Nat) :
    totalFlex hh S T.player z k =
      flexEvent hh S T (rest T.d p) z (clipped q z k) +
      flexEvent hh S T (part T.d p) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flex_tail_zero,flexTail,Wallet.tailRate_zero,split T.d p]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    _ _ (apart T.d p z _)

theorem raw_split (z k : Nat) :
    totalRaw m q h hh S A.player z k =
      rawEvent hh S A (rest A.d p) z (clipped q z k) +
      rawEvent hh S A (part A.d p) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [raw_tail_zero,rawTail,Wallet.tailRate_zero,split A.d p]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (apart A.d p z _)

include room sparse pm pq

theorem flex_necessary (yes : Target.FlexTest hh S m q) (detect : Detects T.d u p) :
    WindowSmall q (flexEvent hh S T (part T.d p)) := by
  simpa only [FinalTests.portion_all] using FinalTests.flex_portion pm pq room sparse yes T
    (detect.real pq) (Spot.always m q)

theorem raw_necessary (yes : Target.RawTest hh S m q) (detect : Detects A.d u p) :
    WindowSmall q (rawEvent hh S A (part A.d p)) := by
  simpa only [FinalTests.portion_all] using FinalTests.raw_portion pm pq room sparse yes A
    (detect.real pq) (Spot.always m q)

variable {B : Rules m q}
include ok

section
variable (detect : Detects T.d u p) (cover : B.Adequate T.d p)
    (sec : Checks S q (B.flex u pm pq S T))
include detect cover sec

theorem flex_part : WindowSmall q (flexEvent hh S T (part T.d p)) :=
  (B.directory T.d u pm pq).flex_event pm pq room ok T (detect.realizes cover pm pq) sparse sec

theorem flex_close : Residual.Close (totalFlex hh S T.player)
    (fun z k ↦ flexEvent hh S T (rest T.d p) z (clipped q z k)) := by
  have small := flex_part (hh := hh) pm pq room ok sparse T detect cover sec
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,flex_split T (p := p),add_sub_cancel_left,le_refl]

end

section
variable (detect : Detects A.d u p) (cover : B.Adequate A.d p)
    (sec : Checks S q (B.raw u pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root u pm pq S A))
include detect cover sec out

theorem raw_part : WindowSmall q (rawEvent hh S A (part A.d p)) :=
  (B.directory A.d u pm pq).raw_event pm pq room ok A (detect.realizes cover pm pq) sparse sec out

theorem raw_close : Residual.Close (totalRaw m q h hh S A.player)
    (fun z k ↦ rawEvent hh S A (rest A.d p) z (clipped q z k)) := by
  have small := raw_part (hh := hh) pm pq room ok sparse A detect cover sec out
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,raw_split A (p := p),add_sub_cancel_left,le_refl]

end

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
