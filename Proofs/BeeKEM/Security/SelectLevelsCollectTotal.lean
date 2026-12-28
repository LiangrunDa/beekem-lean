module

public import Proofs.BeeKEM.Security.SelectLevelsCollectStrip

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Stored

open Lottery.Retry (mean)

theorem upper (q : Nat → Nat) (z : Nat) : Nat.clog 2 (q z+2) ≤ height (doubled q) z :=
  (Nat.clog_mono_right 2 (Nat.add_le_add_right (longer q z) 2)).trans (Family.enough _ z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (w : Schedule q) (c : Distinct.Rank q)

include room

theorem flex_total
    (before : ∀ z i ids, LateKeys.Ceiling ((c z).val+1) (flexPlayer T i z ids)) (z : Nat) :
    totalFlex (Varying.positive (doubled q)) S (tagged pq S.fill w c T) z 1 =
      flexBase hh S c T z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold totalFlex Phase.Randomize.avg flexBase
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,flex_player]
  let B := fun ids ↦ Collect.player (S.fill z) ((c z).val+1) (flexPlayer T i.val z ids)
  have lim : ∀ ids, Game.QueryBound (B ids) (q z+1) :=
    fun ids ↦ Collect.budget _ _ (Actor.tagged_limit (fix T i.val) z ids)
  have eq := Height.flex_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) B lim (room z) (Varying.positive (doubled q) z) (upper q z) (S.enc z) (S.decode z)
  have big := Padding.flex_rate (longer q z) (Varying.positive (doubled q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) B lim (upper q z) (S.enc z) (S.decode z)
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact Collect.flex_rate _ _ (w.pos z) _ _ _ _ (index c z) _ _
    (fun ids ↦ flexPlayer T i.val z (ids ∘ Collect.slot (longer q z))) (fun _ ↦ before z i.val _)

theorem raw_total
    (before : ∀ z i, LateKeys.Ceiling ((c z).val+1) (rawPlayer q A i z)) (z : Nat) :
    totalRaw m (doubled q) (height (doubled q)) (Varying.positive (doubled q)) S
      (original pq S.fill w c A) z 1 = rawBase hh S c A z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold totalRaw Phase.Randomize.avg rawBase
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,raw_player]
  let B := Collect.player (S.fill z) ((c z).val+1) (rawPlayer q A i.val z)
  have lim : Game.QueryBound B (q z+1) :=
    Collect.budget _ _ (Actor.originals_limit q (fix A i.val) z)
  have eq := Height.raw_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) (room z) (Varying.positive (doubled q) z) (upper q z) B lim
  have big := Padding.raw_rate (longer q z) (Varying.positive (doubled q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) (upper q z) B lim
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact Collect.raw_rate _ _ (w.pos z) _ _ _ _ (index c z) _ (before z i.val)

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
