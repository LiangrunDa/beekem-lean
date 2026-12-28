module

public import Proofs.BeeKEM.PPT.Frontier.PorchDescribe
public import Proofs.BeeKEM.PPT.Frontier.PorchEnough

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

namespace Porch

open Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Survey P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

local notation "rows₀" => rowCount q N r
local notation "rows₁" => rowCount q N (Extra.width r s)
local notation "R" => Layers.width rows₀ q
local notation "R₁" => Layers.width rows₁ q

open Notice (transform)
open Levels.Family (cut)
open RandomBits (clipped clipped_le clipped_pos)
open Phase.Private (flexPlayer totalFlex)
open Lottery.Retry (mean)

def opened (m q r : Nat → Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Enough (Varying.positive q z) k i t

theorem opening_describes (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) :
    Describes S T (opening T) (single m q r) (opened m q r) := by
  intro z k hp _ a i x y t
  let A := flexPlayer T a.val z
  let pk := initial x
  let sk := fun u ↦ (S.K z).sk (pk u)
  let f := walk pk sk (A (Derived.tags x) (.inl (.ready pk)))
  let G := Notice.branch (single m q r) z k a i (codeMask f)
  have rel (l : Fin 1) : Covers ((G.policy l).atLog t) (pos z) k i t ↔ Enough (pos z) k i t := by
    refine covers_iff_enough _ ?_ (single_rows m q r z k a i f l t)
    intro u
    change (G.policy l).initial u = false ↔ _
    rw [show (G.policy l).initial = f from single_mask m q r z k a i f l]
    exact walk_prefix (pos z) (S.K z) (S.e z) (transform S m q z) hp A x y u
  change (∃ l, Covers ((G.policy l).atLog t) (pos z) k i t) ↔ _
  exact ⟨by rintro ⟨l,h⟩; exact (rel l).mp h,fun h ↦ ⟨0,(rel 0).mpr h⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem opening_close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) :
    Residual.Close (totalFlex pos S T) (cut q (Records.loss S (transform S m q)
      (fun z a ↦ flexPlayer T a.val z) (opened m q r))) := by
  obtain ⟨u⟩ := efficient_opening p client
  exact Porch.close b hk se client u (single_print p) (opening_safe T) (opening_describes S T)

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
