module

public import Proofs.BeeKEM.PPT.Frontier.NoticeReserve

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

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

open Fields.Layers (FlexBody FlexShape FlexReads Locates polynomial_space system system_time)
open Select.Meter (Actor)
open Moving (compute compute_time compute_value decoded position_time)

theorem body (b : Boxes p) (u : Prints W m Y) (v : Moving.Printed G)
    (client : FlexControl (channel S W m) W U) :
    FlexBody S W (tests Y G S U) :=
  let p' := wider p u
  let b' := boxes b u
  let ⟨a,bound,time,poly,ok⟩ := client.expand p u.width
  let ⟨space,fast,le⟩ := polynomial_space p' b' true
  let srv : Server := ⟨system p' b' true,system_time p' b' true,space,fast⟩
  let ⟨_,c,d,budget⟩ := srv.budget poly
  let view := compute v (srv.session c d) a
  let F := (view ∘ amend u) ∘ decode q r N
  let ff : Time F := ((compute_time p' v _ _ time).comp (amend_time p u)).comp
    (decoded p (layout p v.count))
  let D := tests Y G S U
  let shape : Fields.Layers.FlexShape S D := fun _ _ _ _ ↦ rfl
  let rd : Fields.Layers.FlexReads p D F :=
    fun z k ix bit ps side aux vs keys ↦
      let pair := (finProdFinEquiv.symm ix : Fin (rowCount q N r z) × Wide.Slot (q z))
      let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
      let t : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
      let ids := Function.update (Derived.tags side.1.1.1) t.j aux
      let t' := extend Y t ids
      let ⟨e,acts⟩ := ok t.z t.k t'.a ids
      let w := flexViewCode S W z ps (p.reserve.code z side) aux vs keys
      let eq := compute_value (t := t') (π := t.tagged U) (D := a) (e := e) v y.2.2
        (fun R ↦ (Fields.Layers.Scene.flexible p' t' ps side aux vs keys R).serves b' fast le)
        budget (by simpa only [Ticket.tagged, Phase.Private.fix_eq, t', extend,
          Extra.expand,Extra.unpack_join] using! acts)
      let ready := congrArg view (amend_address (L := N) p u t y.2.2 ps side aux vs keys)
      (congrArg (view ∘ amend u) (decode_value (m := m) z k ix bit w)).trans
        (ready.trans (by
          have same : p'.reserve = p.reserve := reserve_same p u
          simp only [same] at eq
          have self : Function.update (Derived.tags side.1.1.1) t'.j aux t'.j = aux :=
            Function.update_self _ _ _
          erw [self] at eq
          exact eq))
  let advance := position_time p (layout p v.count)
  let loc : Fields.Layers.Locates q (rowCount q N r) (fun z k ↦ (D z k).places) := locations p Y v
  Fields.Layers.flexBody b advance (Fields.Layers.observe_flex_key b advance shape ff rd loc)
    (Fields.Layers.observe_flex_cipher b advance shape ff rd loc)

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
