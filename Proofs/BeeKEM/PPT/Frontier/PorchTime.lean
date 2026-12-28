module

public import Proofs.BeeKEM.PPT.Frontier.PorchSurvey
public import Proofs.BeeKEM.PPT.Frontier.PorchOpening
public import Proofs.BeeKEM.PPT.Frontier.PorchPrefix
public import Proofs.BeeKEM.PPT.Frontier.PorchWalkTime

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

theorem efficient_opening (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T) :
    Nonempty (Efficient S W (opening T)) := by
  obtain ⟨f,time,value⟩ := walk_time p client
  refine ⟨⟨unary_add' p.size.members (.const 1),f,time,?_⟩⟩
  intro t ids pk sk
  rw [value,opening,codeMask_value]

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
