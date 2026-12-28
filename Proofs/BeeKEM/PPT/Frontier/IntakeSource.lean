module

public import Proofs.BeeKEM.PPT.Frontier.IntakeActualBase
public import Proofs.BeeKEM.PPT.Frontier.IntakeLists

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

namespace Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P m q r s}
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

theorem position (p : Inputs S W m q r) (u : Moving.Printed G) :
    ComputableInPolyTime R encUnary encNat :=
  Moving.position_time p (Notice.layout p u.count)

def keySource {Q : Nat → Nat} (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat) :
    Source (rawKey S.T bits m q H Q) :=
  p.shared a p.tagged (unary_add' p.size.size (.const 1))

def encSource {Q : Nat → Nat} (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat) :
    Source (rawEnc S.T bits m q H Q) :=
  let pub := p.publicKeys.both (p.pairs.vector p.size.size)
  let tape := (p.tagged.both pub).both p.extra
  (Source.address a p.size.height).both ((Source.position p.size.size).both tape)

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
