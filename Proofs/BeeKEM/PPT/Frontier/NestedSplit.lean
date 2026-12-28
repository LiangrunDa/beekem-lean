module

public import Proofs.BeeKEM.PPT.Frontier.NestedSplitBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Phase.Private Phase.Private.Window
open Levels.Family.Disclosure.Reads
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

theorem split (m q : Nat → Nat) (F : EndClient.Code) (z a k : Nat) :
    Game.Accept (U := User (m z)) k true = fun t ↦
      EndFilter.scored (EndClient.test m q F z a) k t ∨
      EndFilter.scored (EndClient.test m q (neg F) z a) k t := by
  funext t
  simp only [EndFilter.scored, EndClient.test, neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  apply propext
  tauto

theorem apart (m q : Nat → Nat) (F : EndClient.Code) (z a k : Nat) :
    ∀ t, EndFilter.scored (EndClient.test m q (neg F) z a) k t →
      ¬ EndFilter.scored (EndClient.test m q F z a) k t := by
  intro t yes no
  have off : (!F ((z,a),reportCode (q z) t)) = true := yes.2
  rw [Bool.not_eq_true'] at off
  exact Bool.eq_false_iff.mp off no.2

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_partition (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (F : EndClient.Code) (z k : Nat) :
    totalRaw m q h hh S D z k =
      totalRaw m q h hh S (EndClient.raw q F D (clipped q z k)) z k +
      totalRaw m q h hh S (EndClient.raw q (neg F) D (clipped q z k)) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Many.raw_accept hh S D q z k]
  unfold Many.rawGap totalRaw Phase.Randomize.avg
  simp only [mean, ← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  unfold Residual.rawTotal
  rw [EndClient.raw_play, EndClient.raw_play, EndFilter.raw_rate, EndFilter.raw_rate,
    split m q F z (clipped q z (clipped q z k)) k]
  exact Levels.Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q D j.val z) (S.S z)
    _ _ (apart m q F z _ k)

theorem flex_partition (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (T : Tagged P bits m q σ r) (F : EndClient.Code) (z k : Nat) :
    totalFlex hh S T z k =
      totalFlex hh S (EndClient.flex F T (clipped q z k)) z k +
      totalFlex hh S (EndClient.flex (neg F) T (clipped q z k)) z k := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Many.flex_accept hh S T z k]
  unfold Many.flexGap totalFlex Phase.Randomize.avg
  simp only [mean, ← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  unfold Residual.flexTotal
  rw [EndClient.flex_play, EndClient.flex_play, EndFilter.flex_rate, EndFilter.flex_rate,
    split m q F z (clipped q z (clipped q z k)) k]
  exact Levels.Replay.disjoint_diff (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
    _ _ (apart m q F z _ k)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pieces
