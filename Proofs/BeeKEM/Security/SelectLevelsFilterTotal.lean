module

public import Proofs.BeeKEM.Security.SelectLevelsFilterRows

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

namespace Separation

open Forecast (expanded longer upper Memory FlexOne RawOne)
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (w : Schedule q) (a : Target.Selectors m q) (d : Indices q L)

include room

theorem flex_total
    (before : Target.FlexBefore a T) (z : Nat) :
    totalFlex (Varying.positive (expanded m q)) S (tagged S.fill w a d T) z 1 =
      flexRows (L := L) hh S a T z (w.win z) (d z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold totalFlex Phase.Randomize.avg flexRows
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal,flex_player]
  let B := fun ids ↦ FilterBook.part (w.win z) (a z).2.2.1 (d z) (flexPlayer T i.val z ids)
  have lim : ∀ ids, Game.QueryBound (B ids) (q z+1) :=
    fun ids ↦ FilterBook.budget _ _ _ (Actor.tagged_limit (fix T i.val) z ids)
  have eq := Height.flex_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) B lim (room z) (Varying.positive (expanded m q) z) (upper m q z) (S.enc z) (S.decode z)
  have big := Padding.flex_rate (longer m q z) (Varying.positive (expanded m q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) B lim (upper m q z) (S.enc z) (S.decode z)
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact FilterBook.flex_rate _ _ _ _ _ _ _ _ _
    (fun ids ↦ flexPlayer T i.val z (ids ∘ Collect.slot (longer m q z))) (w.pos z) (fun _ ↦ before z i.val _)

theorem raw_total
    (before : Target.RawBefore a A) (z : Nat) :
    totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S
      (original S.fill w a d A) z 1 = rawRows (L := L) hh S a A z (w.win z) (d z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable

  unfold totalRaw Phase.Randomize.avg rawRows
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal,raw_player]
  let B := FilterBook.part (w.win z) (a z).2.2.1 (d z) (rawPlayer q A i.val z)
  have lim : Game.QueryBound B (q z+1) :=
    FilterBook.budget _ _ _ (Actor.originals_limit q (fix A i.val) z)
  have eq := Height.raw_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) (room z) (Varying.positive (expanded m q) z) (upper m q z) B lim
  have big := Padding.raw_rate (longer m q z) (Varying.positive (expanded m q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) (upper m q z) B lim
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact FilterBook.raw_rate _ _ _ _ _ _ _ _ (w.pos z) (before z i.val)

end Separation

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
