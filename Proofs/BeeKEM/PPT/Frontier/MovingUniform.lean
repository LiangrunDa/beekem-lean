module

public import Proofs.BeeKEM.PPT.Frontier.MovingCompute
public import Proofs.BeeKEM.PPT.Frontier.MovingTrials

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

namespace Moving

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

variable {σ : Nat → Type} {p : Inputs S W m q r}
variable {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {B : Nat → Phase.Private.Original P bits m σ r}

open Fields.Layers (FlexBody RawBody FlexShape RawShape FlexReads RawReads Locates
  polynomial_space system system_time)
open Select.Meter (Actor)
local notation "N" => size L (Varying.height q)

theorem raw_body (b : Boxes p) (u : Printed G)
    (client : RawControl (channel S W m) q B) :
    RawBody S W (rawTests G S B) :=
  let ⟨a,bound,time,poly,ok⟩ := client
  let ⟨space,fast,le⟩ := polynomial_space p b false
  let srv : Server := ⟨system p b false,system_time p b false,space,fast⟩
  let ⟨_,c,d,budget⟩ := srv.budget poly
  let view := compute u (srv.session c d) a
  let F := view ∘ decode q r N
  let ff : Time F := (compute_time p u _ _ time).comp (decoded p u)
  let D := rawTests G S B
  let shape : Fields.Layers.RawShape S D := fun _ _ _ _ ↦ ⟨rfl,rfl⟩
  let rd : Fields.Layers.RawReads p D F :=
    fun z k ix bit ps side vs keys ↦
      let pair := (finProdFinEquiv.symm ix : Fin (rowCount q N r z) × Wide.Slot (q z))
      let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
      let t : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
      let ⟨e,acts⟩ := ok t.z t.k t.a
      let w := rawViewCode W z ps (p.reserve.code z side) vs keys
      let eq := compute_value (π := t.original B) (D := a) (e := e) u y.2.2
        (fun R ↦ (Fields.Layers.Scene.raw p t ps side vs keys R).serves b fast le)
        budget (by simpa only [Ticket.original, Actor.fixed, Phase.Private.fix_eq] using! acts)
      (congrArg view (decode_value (m := m) z k ix bit w)).trans eq
  let pos := position_time p u
  let loc : Fields.Layers.Locates q (rowCount q N r) (fun z k ↦ (D z k).places) := locations p u
  Fields.Layers.rawBody b pos (Fields.Layers.observe_raw_key b pos shape ff rd loc)
    (Fields.Layers.observe_raw_cipher b pos shape ff rd loc) (Fields.Layers.observe_root b pos shape ff rd loc)

theorem flex_body (b : Boxes p) (u : Printed G)
    (client : FlexControl (channel S W m) W U) :
    FlexBody S W (flexTests G S U) :=
  let ⟨a,bound,time,poly,ok⟩ := client
  let ⟨space,fast,le⟩ := polynomial_space p b true
  let srv : Server := ⟨system p b true,system_time p b true,space,fast⟩
  let ⟨_,c,d,budget⟩ := srv.budget poly
  let view := compute u (srv.session c d) a
  let F := view ∘ decode q r N
  let ff : Time F := (compute_time p u _ _ time).comp (decoded p u)
  let D := flexTests G S U
  let shape : Fields.Layers.FlexShape S D := fun _ _ _ _ ↦ rfl
  let rd : Fields.Layers.FlexReads p D F :=
    fun z k ix bit ps side aux vs keys ↦
      let pair := (finProdFinEquiv.symm ix : Fin (rowCount q N r z) × Wide.Slot (q z))
      let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
      let t : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
      let ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
      let w := flexViewCode S W z ps (p.reserve.code z side) aux vs keys
      let eq := compute_value (π := t.tagged U) (D := a) (e := e) u y.2.2
        (fun R ↦ (Fields.Layers.Scene.flexible p t ps side aux vs keys R).serves b fast le)
        budget (by simpa only [Ticket.tagged, Phase.Private.fix_eq] using! acts)
      (congrArg view (decode_value (m := m) z k ix bit w)).trans (by simpa only [Function.update_self] using! eq)
  let pos := position_time p u
  let loc : Fields.Layers.Locates q (rowCount q N r) (fun z k ↦ (D z k).places) := locations p u
  Fields.Layers.flexBody b pos (Fields.Layers.observe_flex_key b pos shape ff rd loc)
    (Fields.Layers.observe_flex_cipher b pos shape ff rd loc)

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
