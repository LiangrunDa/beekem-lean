module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumProduct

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (D : Source m q) (R : Nat) (pl : PolyBound L)

theorem split_score (d : Target.Selectors m q) (W : Law m) (F : Spot.Score m)
    (add : ∀ z k, Spot.Additive (F z k)) (z k) :
    F z k (lost pm pq D d R W pl z k) = F z k (residue pm pq D d R W pl z k) +
      F z k (exception pm pq D d R W pl z k) := by
  have eq : lost pm pq D d R W pl z k =
      fun t ↦ residue pm pq D d R W pl z k t ∨ exception pm pq D d R W pl z k t := by
    funext t
    apply propext
    unfold residue exception
    tauto
  rw [eq]
  exact (add z k).2 _ _ (fun _ h r ↦ r.2 h.2)

variable (sparse : ActiveSparse S)
include pm pq room ok sparse

theorem flex_pair (T : FlexCase P bits m q) (sec : Checks S q
    ((menu pm pq D T.d R (flexLaw hh S T) pl).flex (Spot.always m q) pm pq S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (residue pm pq D T.d R (flexLaw hh S T) pl)
        z (clipped q z k)) := by
  let W := flexLaw hh S T
  let B := menu pm pq D T.d R W pl
  have tiny := flex_of_on T ((flex_compares hh S T).small.mp (small pm pq D T.d R W pl))
  refine close_trans (B.flex_gap pm pq room ok sparse T sec) ?_
  refine ((window_iff _ _).mpr tiny).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : flexEvent hh S T (B.gap T.d (Slice.clear T.d)) z j =
      flexEvent hh S T (residue pm pq D T.d R W pl) z j +
      flexEvent hh S T (exception pm pq D T.d R W pl) z j :=
    split_score pm pq D R pl T.d W _ (flex_additive hh S T) z j
  simp only [magnitude,flexPair,add_sub_add_left_eq_sub]
  rw [eq,add_sub_cancel_left]

theorem raw_pair (A : RawCase P bits m q) (sec : Checks S q
    ((menu pm pq D A.d R (rawLaw hh S A) pl).raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      ((menu pm pq D A.d R (rawLaw hh S A) pl).root (Spot.always m q) pm pq S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (residue pm pq D A.d R (rawLaw hh S A) pl)
        z (clipped q z k)) := by
  let W := rawLaw hh S A
  let B := menu pm pq D A.d R W pl
  have tiny := raw_of_on A ((raw_compares hh S A).small.mp (small pm pq D A.d R W pl))
  refine close_trans (B.raw_gap pm pq room ok sparse A sec out) ?_
  refine ((window_iff _ _).mpr tiny).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : rawEvent hh S A (B.gap A.d (Slice.clear A.d)) z j =
      rawEvent hh S A (residue pm pq D A.d R W pl) z j +
      rawEvent hh S A (exception pm pq D A.d R W pl) z j :=
    split_score pm pq D R pl A.d W _ (raw_additive hh S A) z j
  simp only [magnitude,rawPair,add_sub_add_left_eq_sub]
  rw [eq,add_sub_cancel_left]

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
