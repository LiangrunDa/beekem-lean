module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSliceParts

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

variable {B : Rules m q}

section
variable (T : FlexCase P bits m q)

theorem flex_failed (w p : PublicEvent m) :
    flexEvent hh S T (failed T.d w p) =
      fun z k ↦ flexEvent hh S T (conflict T.d w) z k +
        flexEvent hh S T (high T.d w p) z k := by
  funext z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    _ _ (different T.d w p z k)

theorem flex_rejected (w p : PublicEvent m) (z k : Nat) :
    flexEvent hh S T (rejected T.d w p) z k =
      flexPair hh S T (failed T.d w p) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    _ _ (separate T.d w p z k)

include room ok sparse pm pq in
theorem flex_pair (detect : Detects T.d u p) (cover : B.Adequate T.d p)
    (sub : RealSub q (part T.d p) (part T.d w))
    (safe : RealSub q (part T.d w) (part T.d (clear T.d)))
    (sec : Checks S q (B.flex u pm pq S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (failed T.d w p) z (clipped q z k)) := by
  simp only [← flex_rejected T]
  exact close_trans (flex_close pm pq room ok sparse T detect cover sec)
    ((decompose sub safe).flex_active pm pq room sparse T)

end

section
variable (A : RawCase P bits m q)

theorem raw_failed (w p : PublicEvent m) :
    rawEvent hh S A (failed A.d w p) =
      fun z k ↦ rawEvent hh S A (conflict A.d w) z k +
        rawEvent hh S A (high A.d w p) z k := by
  funext z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (different A.d w p z k)

theorem raw_rejected (w p : PublicEvent m) (z k : Nat) :
    rawEvent hh S A (rejected A.d w p) z k =
      rawPair hh S A (failed A.d w p) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (separate A.d w p z k)

include room ok sparse pm pq in
theorem raw_pair (detect : Detects A.d u p) (cover : B.Adequate A.d p)
    (sub : RealSub q (part A.d p) (part A.d w))
    (safe : RealSub q (part A.d w) (part A.d (clear A.d)))
    (sec : Checks S q (B.raw u pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root u pm pq S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (failed A.d w p) z (clipped q z k)) := by
  simp only [← raw_rejected A]
  exact close_trans (raw_close pm pq room ok sparse A detect cover sec out)
    ((decompose sub safe).raw_active pm pq room sparse A)

end

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
