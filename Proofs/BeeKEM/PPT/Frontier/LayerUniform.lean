module

public import Proofs.BeeKEM.PPT.Frontier.LayerRun
public import Proofs.BeeKEM.PPT.Frontier.LayerClose
public import Proofs.BeeKEM.PPT.Frontier.LayerObserve

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {flex : Bool}
    {t : Seat m q r} {v : t.Scene P bits} {R : Levels.Profile (m t.z) (q t.z)} {w : Word}
variable {L : Nat → Nat} {G : Plans m q (Varying.height q) L r}
variable {A : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}

theorem raw_body (b : Boxes p) (u : Printed G)
    (client : RawClient (channel S W m) q A) :
    RawBody S W (rawPlan G (Varying.positive q) S A) := by
  obtain ⟨a,bound,time,poly,ok⟩ := client.control
  obtain ⟨space,fast,le⟩ := polynomial_space p b false
  let srv : Server := ⟨system p b false,system_time p b false,space,fast⟩
  obtain ⟨limit,c,d,budget⟩ := srv.budget poly
  let F := decideCell u (srv.session c d) a ∘ decode q r L
  have ff : Time F := (decideCell_time u _ time).comp (decode_time p u)
  let D := rawPlan G (Varying.positive q) S A
  have shape : RawShape S D := fun _ _ _ _ ↦ ⟨rfl,rfl⟩
  have rd : RawReads p D F := by
    intro z k ix bit ps side vs keys
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q L r z) × Wide.Slot (q z))
    let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (L z))
    let t : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
    obtain ⟨e,acts⟩ := ok t.z t.k t.a
    have impl := Scene.raw p t ps side vs keys (layer G t y.2.2)
    have eq := decideCell_value (π := t.original (fun _ ↦ A)) (D := a) (e := e) u y.2.2
      (impl.serves b fast le) budget (by
        simp only [Ticket.original, Actor.fixed, Phase.Private.fix_eq]
        exact acts)
    dsimp only [F, Function.comp_apply]
    rw [decode_value (m := m) z k ix bit]
    exact eq
  have pos := position_time p u
  have loc : Locates q (rowCount q L r) (fun z k ↦ (D z k).places) := locations p u
  exact rawBody b pos (observe_raw_key b pos shape ff rd loc)
    (observe_raw_cipher b pos shape ff rd loc) (observe_root b pos shape ff rd loc)

theorem flex_body (b : Boxes p) (u : Printed G)
    (client : FlexClient (channel S W m) W T) :
    FlexBody S W (flexPlan G (Varying.positive q) S T) := by
  obtain ⟨a,bound,time,poly,ok⟩ := client.control
  obtain ⟨space,fast,le⟩ := polynomial_space p b true
  let srv : Server := ⟨system p b true,system_time p b true,space,fast⟩
  obtain ⟨limit,c,d,budget⟩ := srv.budget poly
  let F := decideCell u (srv.session c d) a ∘ decode q r L
  have ff : Time F := (decideCell_time u _ time).comp (decode_time p u)
  let D := flexPlan G (Varying.positive q) S T
  have shape : FlexShape S D := fun _ _ _ _ ↦ rfl
  have rd : FlexReads p D F := by
    intro z k ix bit ps side aux vs keys
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q L r z) × Wide.Slot (q z))
    let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (L z))
    let t : Seat m q r := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
    obtain ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
    have impl := Scene.flexible p t ps side aux vs keys (layer G t y.2.2)
    have eq := decideCell_value (π := t.tagged (fun _ ↦ T)) (D := a) (e := e) u y.2.2
      (impl.serves b fast le) budget (by
        simp only [Ticket.tagged, Phase.Private.fix_eq]
        exact acts)
    dsimp only [F, Function.comp_apply]
    rw [decode_value (m := m) z k ix bit]
    simp only [Function.update_self] at eq
    exact eq
  have pos := position_time p u
  have loc : Locates q (rowCount q L r) (fun z k ↦ (D z k).places) := locations p u
  exact flexBody b pos (observe_flex_key b pos shape ff rd loc)
    (observe_flex_cipher b pos shape ff rd loc)

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
