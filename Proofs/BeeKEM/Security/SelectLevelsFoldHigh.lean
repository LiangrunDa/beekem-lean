module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBudget
public import Proofs.BeeKEM.Security.SelectLevelsGrowSeparate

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

variable (d : Target.Selectors m q) (L : Nat → Nat)

def high : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ overdue d z k t ∧
    L z < price (Varying.positive q z) k (d z).2.2.1 t

theorem overdue_iff {z k : Nat} {t : Transcript (User (m z))} (pos : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    overdue d z k t ↔
      Screen.Accept k (d z).2.2.1.val t ∧ ¬ Full (Varying.positive q z) k (d z).2.2.1 t := by
  rw [← denied_overdue d z k pos t run.log,Participation.Denied]
  exact and_congr_right fun hit ↦ not_congr (run.checked hit).symm

theorem high_iff {z k : Nat} {t : Transcript (User (m z))} (pos : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) :
    high d L z k t ↔ Screen.Accept k (d z).2.2.1.val t ∧
      Full (Varying.positive q z) k (d z).2.2.1 t ∧
      L z < price (Varying.positive q z) k (d z).2.2.1 t := by
  rw [high,overdue_iff d pos run]
  exact and_congr_right fun hit ↦ by simp only [hit,true_and,not_not]

def union : PublicEvent m := fun z k t ↦ overdue d z k t ∨ high d L z k t

theorem decomposition : RealIff q (rest d L) (union d L) := by
  intro z k pos _ t run
  rw [union,high_iff d L pos run,overdue_iff d pos run,rest,light,← not_le]
  tauto

theorem disjoint (z k t) (yes : high d L z k t) : ¬ overdue d z k t := yes.2.1

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {L} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (sparse : ActiveSparse S)

section
variable (T : FlexCase P bits m q)

theorem flex_union (z k : Nat) :
    flexEvent hh S T (union T.d L) z k = flexPair hh S T (high T.d L) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z) (S.S z)
    _ _ (disjoint T.d L z k)

include room ok sparse in
theorem flex_pair (sec : Checks S q (flex pm pq pl (Spot.always m q) S T)) :
    Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexPair hh S T (high T.d L) z (clipped q z k)) := by
  simp only [← flex_union T]
  exact close_trans (flex_close pm pq pl room ok T sparse sec)
    ((decomposition T.d L).flex_active pm pq room sparse T)

end

section
variable (A : RawCase P bits m q)

theorem raw_union (z k : Nat) :
    rawEvent hh S A (union A.d L) z k = rawPair hh S A (high A.d L) z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) _ _ (disjoint A.d L z k)

include room ok sparse in
theorem raw_pair (sec : Checks S q (raw pm pq pl (Spot.always m q) S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (root pm pq pl (Spot.always m q) S A)) :
    Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawPair hh S A (high A.d L) z (clipped q z k)) := by
  simp only [← raw_union A]
  exact close_trans (raw_close pm pq pl room ok A sparse sec out)
    ((decomposition A.d L).raw_active pm pq room sparse A)

end

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
