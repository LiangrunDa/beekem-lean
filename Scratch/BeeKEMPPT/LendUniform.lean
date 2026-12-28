module

public import Scratch.BeeKEMPPT.LendSheet
public import Scratch.BeeKEMPPT.LendExtend
public import Scratch.BeeKEMPPT.LendView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Lend

open Copies (Bank bank)
open Adaptive (Policy Listing Jobs)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Layers (address decode decode_value splitRow rows rowCount direction FlexSheet FlexSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)
open Residual (magnitude Amount)
open Lottery.Retry (mean)
open Levels.Family (cut scale_small)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => Moving.size L H

variable {G : Books m q L}
    {U : Nat → Phase.Private.Tagged P bits m q σ (width bits m q r)}

open Fields.Layers (FlexBody)

theorem flex_body (b : Boxes p) (u : Printed G)
    (client : FlexControl (channel S W m) W U) :
    FlexBody S W (tests G S U) := by
  let p' := longer p
  let b' : Boxes p' := ⟨b.encrypt,b.time,b.ok⟩
  obtain ⟨view,quick,eq⟩ := view_exists b' (u.book _) client
  let F := view ∘ enrich p u ∘ decode q r N
  have ff : Time F := quick.comp ((enrich_time p u).comp (Moving.decoded p (u.book r)))
  let D := tests G S U
  have shape : Fields.Layers.FlexShape S D := fun _ _ _ _ ↦ rfl
  have rd : Fields.Layers.FlexReads p D F := by
    intro z k ix bit ps side aux vs keys
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q N r z) × Wide.Slot (q z))
    let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
    let t₀ : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
    let t := extend t₀ S (funds (layer G z k y.2.1 y.2.2) (pos z) (S.fill z) side.1.1.1)
    let w := flexViewCode S W z ps (p.reserve.code z side) aux vs keys
    exact (congrArg view ((congrArg (enrich p u) (decode_value (m := m) z k ix bit w)).trans
      (enrich_value p u t₀ y.2.2 ps side aux vs keys))).trans (eq t y.2.2 ps side aux vs keys)
  have hw := Moving.position_time p (u.book r)
  have loc : Fields.Layers.Locates q (rowCount q N r) (fun z k ↦ (D z k).places) :=
    Moving.locations p (u.book r)
  exact Fields.Layers.flexBody b hw (Fields.Layers.observe_flex_key b hw shape ff rd loc)
    (Fields.Layers.observe_flex_cipher b hw shape ff rd loc)

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
