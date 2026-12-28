module

public import Proofs.BeeKEM.PPT.Frontier.NoticeMinus
public import Proofs.BeeKEM.PPT.Frontier.MovingBalance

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

noncomputable def missed (S : Setup P bits) (Y : Signal P q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i : Wide.Slot (q z), diff
    (Adaptive.axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer (U (clipped q z k)) a.val z) i (S.S z)
      (fun x t ↦ Screen.Accept k i.val t ∧ ¬admits Y G z k a i (Derived.tags x) t))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

theorem total_diff (S : Setup P bits) (Y : Signal P q r s)
    (G : Moving.Plans m q L (Extra.width r s)) (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) :
    Moving.overall (r := r) S (transform S m q) (fun t j a ↦ flexPlayer (U j) a.val t) z k -
      missed S Y G U z k = accepted S Y G U z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let d := generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)
  let X := U (clipped q z k)
  unfold Moving.overall missed accepted
  rw [mean_subtract]
  apply congrArg mean
  funext a
  let A := flexPlayer X a.val z
  have eq := Screen.sum d (transform S m q z) (fun x ↦ A (Derived.tags x)) k
    (draws (S.S z) (m z) (q z) (H z)) (fun _ ↦ Actor.tagged_limit (fix X a.val) z _)
  erw [eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let minus := subtract_missed (pos z) k i (S.K z) (S.e z) (transform S m q z) A (S.S z)
    (fun x ↦ admits Y G z k a i (Derived.tags x))
  rw [diff, diff, diff, sub_sub_sub_comm]
  exact congrArg₂ (· - ·) (minus true) (minus false)

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexControl (channel S W m) W U) (u : Fast W m Y) (v : Moving.Printed G) :
    Residual.Close (fun z k ↦ totalFlex pos S (U (clipped q z k)) z k)
      (cut q (missed S Y G U)) := by
  rw [← Moving.flex_total S U]
  have eq : (fun z k ↦ cut q (Moving.overall (r := r) S (transform S m q)
      (fun t j a ↦ flexPlayer (U j) a.val t)) z k - cut q (missed S Y G U) z k) =
      cut q (accepted S Y G U) :=
    funext fun z ↦ funext fun k ↦ total_diff S Y G U z (clipped q z k)
  exact Eq.mpr (congrArg (fun x ↦ UniformSmall (magnitude x)) eq) (secure_piece b hk se client u v)

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
