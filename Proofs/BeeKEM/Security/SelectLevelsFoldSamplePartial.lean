module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleSlice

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

namespace Slice

open Registration

variable {d : Target.Selectors m q} {p : PublicEvent m} {u : Spot.Test m q}
    {R : Rules m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (sparse : ActiveSparse S)

section
variable (T : FlexCase P bits m q)

theorem flex_parts :
    flexEvent hh S T (part T.d p) = (fun z k ↦
      flexEvent hh S T (captured R T.d p) z k + flexEvent hh S T (shortfall R T.d p) z k) := by
  funext z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flexEvent,partition R T.d p]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    _ _ (separate_short R T.d p z k)

variable (on : OnCovered R T.d u p)
    (few : WindowSmall q (flexEvent hh S T (shortfall R T.d p)))
    (sec : Checks S q (R.flex u pm pq S T))
include room ok sparse on few sec

theorem flex_approximate : WindowSmall q (flexEvent hh S T (part T.d p)) := by
  rw [flex_parts T (R := R)]
  exact WindowSmall.plus ((R.directory T.d u pm pq).flex_event pm pq room ok T
    (on.realizes pm pq) sparse sec) few

theorem flex_partial : Residual.Close (totalFlex hh S T.player)
    (fun z k ↦ flexEvent hh S T (rest T.d p) z (clipped q z k)) := by
  have small := flex_approximate pm pq room ok sparse T on few sec
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,flex_split T (p := p),add_sub_cancel_left,le_refl]

end

section
variable (A : RawCase P bits m q)

theorem raw_parts :
    rawEvent hh S A (part A.d p) = (fun z k ↦
      rawEvent hh S A (captured R A.d p) z k + rawEvent hh S A (shortfall R A.d p) z k) := by
  funext z k
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [rawEvent,partition R A.d p]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (separate_short R A.d p z k)

variable (on : OnCovered R A.d u p)
    (few : WindowSmall q (rawEvent hh S A (shortfall R A.d p)))
    (sec : Checks S q (R.raw u pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (R.root u pm pq S A))
include room ok sparse on few sec out

theorem raw_approximate : WindowSmall q (rawEvent hh S A (part A.d p)) := by
  rw [raw_parts A (R := R)]
  exact WindowSmall.plus ((R.directory A.d u pm pq).raw_event pm pq room ok A
    (on.realizes pm pq) sparse sec out) few

theorem raw_partial : Residual.Close (totalRaw m q h hh S A.player)
    (fun z k ↦ rawEvent hh S A (rest A.d p) z (clipped q z k)) := by
  have small := raw_approximate pm pq room ok sparse A on few sec out
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,raw_split A (p := p),add_sub_cancel_left,le_refl]

end

end Slice

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
