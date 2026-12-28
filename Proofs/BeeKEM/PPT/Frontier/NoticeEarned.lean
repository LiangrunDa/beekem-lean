module

public import Proofs.BeeKEM.PPT.Frontier.NoticeBalance

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Notice

open Phase.Private.Window
open Moving (size)

open Phase.Private (fix flexPlayer totalFlex)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)
open Layers (loss flexGain FlexBody)
open Levels.Family (cut scale_small)
open scoped ENNReal
variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def earned (S : Setup P bits) (Y : Signal P q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i, diff (axis (Y z k a i) (pos z) k i
    (flexPlayer (U (clipped q z k)) a.val z) (S.S z) (branch G z k a i) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem earned_small (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (pl : PolyBound L) (sound : Moving.Sound G) (ok : FlexBody S W (tests Y G S U)) :
    UniformSmall (magnitude (cut q (earned S Y G U))) := by
  refine scale_small (Moving.factor_poly (bounded p.size.queries) pl) (ok.small p hk se) ?_
  intro z k hp
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let j := clipped q z k
  dsimp only [cut, earned]
  rw [point, ← average]
  apply congrArg mean
  funext a
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have yes := sound z j (clipped_pos q z hp) (clipped_le q z k)
  exact balance (Y z j a i) (branch G z j a i) (pos z) (S.fill z) j (S.pad z) i
    (flexPlayer (U (clipped q z j)) a.val z) (S.enc z) (S.S z) (S.K z) (S.e z)
    (S.consistent z) (S.independent z) (Nat.lt_succ_self _)
    (fun d ↦ sound.positive z j (clipped_pos q z hp) (clipped_le q z k)
      (Extra.join r s z (a,d)) i)
    (fun d ↦ (yes (Extra.join r s z (a,d)) i).2)
    (S.decode z) (S.parse z) (S.uniformKey z)
    (Actor.tagged_limit (fix (U (clipped q z j)) a.val) z)

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
