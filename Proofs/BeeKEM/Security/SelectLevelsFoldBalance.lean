module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThreshold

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

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) (u : Spot.Test m q)

noncomputable def flex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (directory pm pq pl T.d u).flexTests (Varying.positive q) S T

noncomputable def raw (S : Setup P bits) (A : RawCase P bits m q) :=
  (directory pm pq pl A.d u).rawTests (Varying.positive q) S A

noncomputable def root (S : Setup P bits) (A : RawCase P bits m q) :=
  (directory pm pq pl A.d u).rootTests (Varying.positive q) S A

theorem split (L : Nat → Nat) (z k : Nat) : Screen.Accept (U := User (m z)) k (d z).2.2.1.val =
    fun t ↦ rest d L z k t ∨ low d L z k t := by
  funext t
  apply propext
  exact ⟨fun hit ↦ (Classical.em (light d L z k t)).symm.imp (And.intro hit) (And.intro hit),
    fun parts ↦ parts.elim And.left And.left⟩

theorem apart (L : Nat → Nat) (z k t) (yes : low d L z k t) : ¬ rest d L z k t :=
  fun bad ↦ bad.2 yes.2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_split (z k : Nat) :
    totalFlex hh S T.player z k =
      flexEvent hh S T (rest T.d L) z (clipped q z k) +
      flexEvent hh S T (low T.d L) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flex_tail_zero,flexTail,Wallet.tailRate_zero,split T.d L]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    _ _ (apart T.d L z _)

theorem raw_split (z k : Nat) :
    totalRaw m q h hh S A.player z k =
      rawEvent hh S A (rest A.d L) z (clipped q z k) +
      rawEvent hh S A (low A.d L) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [raw_tail_zero,rawTail,Wallet.tailRate_zero,split A.d L]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (apart A.d L z _)

variable (sparse : ActiveSparse S)
include room ok sparse

theorem flex_piece (sec : Checks S q (flex pm pq pl u S T)) :
    WindowSmall q (flexEvent hh S T (piece T.d u L)) :=
  (directory pm pq pl T.d u).flex_event pm pq room ok T (realizes pm pq pl T.d u) sparse sec

theorem raw_piece (sec : Checks S q (raw pm pq pl u S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl u S A)) :
    WindowSmall q (rawEvent hh S A (piece A.d u L)) :=
  (directory pm pq pl A.d u).raw_event pm pq room ok A (realizes pm pq pl A.d u) sparse sec out

local notation "allT" => Spot.always m q

theorem flex_close (sec : Checks S q (flex pm pq pl allT S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (rest T.d L) z (clipped q z k)) := by
  have small := (directory pm pq pl T.d allT).flex_event pm pq (hh := hh) room ok T
    (realizes_low pm pq pl T.d) sparse sec
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,flex_split T (L := L),add_sub_cancel_left,le_refl]

theorem raw_close (sec : Checks S q (raw pm pq pl allT S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl allT S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (rest A.d L) z (clipped q z k)) := by
  have small := (directory pm pq pl A.d allT).raw_event pm pq (hh := hh) room ok A
    (realizes_low pm pq pl A.d) sparse sec out
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,raw_split A (L := L),add_sub_cancel_left,le_refl]

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
