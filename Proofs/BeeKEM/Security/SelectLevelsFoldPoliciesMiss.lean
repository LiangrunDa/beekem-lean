module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoliciesRules
public import Proofs.BeeKEM.Security.SelectLevelsLayerFamily
public import Proofs.BeeKEM.Security.SelectLevelsHeightPending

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

namespace Rules

variable (B : Rules m q) (d : Target.Selectors m q)

def missed : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ B.covers d z k t

theorem split (z k : Nat) : Screen.Accept (U := User (m z)) k (d z).2.2.1.val =
    fun t ↦ B.missed d z k t ∨ B.selected d (Spot.always m q) z k t := by
  funext t
  apply propext
  simp only [missed,selected,Spot.always,true_and]
  exact ⟨fun hit ↦ (Classical.em (B.covers d z k t)).symm.imp (And.intro hit) (And.intro hit),
    fun parts ↦ parts.elim And.left And.left⟩

theorem apart (z k t) (yes : B.selected d (Spot.always m q) z k t) : ¬ B.missed d z k t :=
  fun bad ↦ bad.2 yes.2.2

open Varying (height poly_height)
open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (T : FlexCase P bits m q) (A : RawCase P bits m q)

theorem flex_split (z k : Nat) :
    totalFlex hh S T.player z k =
      flexEvent hh S T (B.missed T.d) z (clipped q z k) +
      flexEvent hh S T (B.selected T.d (Spot.always m q)) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flex_tail_zero,flexTail,Wallet.tailRate_zero,B.split]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    _ _ (B.apart T.d z _)

theorem raw_split (z k : Nat) :
    totalRaw m q h hh S A.player z k =
      rawEvent hh S A (B.missed A.d) z (clipped q z k) +
      rawEvent hh S A (B.selected A.d (Spot.always m q)) z (clipped q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [raw_tail_zero,rawTail,Wallet.tailRate_zero,B.split]
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    _ _ (B.apart A.d z _)

variable (sparse : ActiveSparse S)
include room ok sparse

theorem flex_close (sec : Checks S q (B.flex (Spot.always m q) pm pq S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (B.missed T.d) z (clipped q z k)) := by
  have small := B.flex_selected (Spot.always m q) pm pq (hh := hh) room ok T sparse sec
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,B.flex_split,add_sub_cancel_left,le_refl]

theorem raw_close (sec : Checks S q (B.raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root (Spot.always m q) pm pq S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (B.missed A.d) z (clipped q z k)) := by
  have small := B.raw_selected (Spot.always m q) pm pq (hh := hh) room ok A sparse sec out
  refine ((window_iff _ _).mpr small).mono fun z k _ ↦ ?_
  simp only [magnitude,B.raw_split,add_sub_cancel_left,le_refl]

theorem flex_iff (sec : Checks S q (B.flex (Spot.always m q) pm pq S T)) :
    UniformSmall (flexKI S hh T.player) ↔ WindowSmall q (flexEvent hh S T (B.missed T.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,(B.flex_close pm pq room ok T sparse sec).iff_small,window_iff]

theorem raw_iff (sec : Checks S q (B.raw (Spot.always m q) pm pq S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.root (Spot.always m q) pm pq S A)) :
    UniformSmall (rawKI S hh A.player q) ↔ WindowSmall q (rawEvent hh S A (B.missed A.d)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,(B.raw_close pm pq room ok A sparse sec out).iff_small,window_iff]

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
