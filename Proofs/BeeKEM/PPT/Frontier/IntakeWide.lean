module

public import Proofs.BeeKEM.PPT.Frontier.IntakeActual

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels (Trials)
open Levels.Meter
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat rowCount splitRow direction decode decode_value polynomial_space system system_time)
open Moving (compute compute_time compute_value)

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {G : Moving.Plans m q L (Extra.width r s)}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "N" => Moving.size L H
local notation "R" => Extra.width r s

theorem wide_position (p : Inputs S W m q r) (ps : ComputableInPolyTime s encUnary encUnary)
    (u : Moving.Printed G) :
    ComputableInPolyTime (Layers.width (rowCount q N R) q) encUnary encNat :=
  Moving.position_time (Notice.wider p ((Notice.defaultFast p ps).prints p)) u

theorem wide_work (b : Boxes p) (ps : ComputableInPolyTime s encUnary encUnary)
    (u : Moving.Printed G) (client : FlexControl (channel S W m) W U) :
    let D := Moving.flexTests G S (fun j ↦ Extra.expand s (U j))
    let pos := wide_position p ps u
    KeyWork (p.shared pos p.tagged (unary_add' p.size.size (.const 1))) (Wire.keyInput S W frame)
      (fun z k x ↦ DerivedCode.request (D z k).places (D z k).device x.1 x.2.1 x.2.2) ∧
    CipherWork (p.encrypted pos p.tagged) S W.ciphertext
      (fun z k x ↦ DerivedCode.encrypt (D z k).places (D z k).device x.1 x.2.1 x.2.2) := by
  intro D pos
  let v := (Notice.defaultFast p ps).prints p
  let p' := Notice.wider p v
  let b' := Notice.boxes b v
  obtain ⟨a,bound,time,poly,ok⟩ := client.expand p ps
  obtain ⟨space,fast,le⟩ := polynomial_space p' b' true
  let srv : Server := ⟨system p' b' true, system_time p' b' true, space, fast⟩
  obtain ⟨_,c,d,budget⟩ := srv.budget poly
  let view := compute u (srv.session c d) a
  let F := view ∘ decode q R N
  have ff : Time F := (compute_time p' u _ _ time).comp (Moving.decoded p' u)
  have shape : Layers.FlexShape S D := fun _ _ _ _ ↦ rfl
  have rd : Layers.FlexReads p' D F := by
    intro z k ix bit pub side aux vs keys
    let pair := (finProdFinEquiv.symm ix : Fin (rowCount q N R z) × Wide.Slot (q z))
    let y := (splitRow pair.1 : Fin (Phase.Private.count R z) × Wide.Slot (q z) × Fin (N z))
    let t : Seat m q R := ⟨z,k,y.1,y.2.1,pair.2,direction y.2.1 pair.2 bit⟩
    obtain ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
    let w := flexViewCode S W z pub (p'.reserve.code z side) aux vs keys
    have eq := compute_value (π := t.tagged (fun j ↦ Extra.expand s (U j))) (D := a) (e := e)
      u y.2.2 (fun M ↦ (Layers.Scene.flexible p' t pub side aux vs keys M).serves b' fast le)
      budget (by simpa only [Ticket.tagged, Phase.Private.fix_eq] using! acts)
    exact (congrArg view (decode_value (m := m) z k ix bit w)).trans
      (by simpa only [Function.update_self] using! eq)
  have loc : Layers.Locates q (rowCount q N R) (fun z k ↦ (D z k).places) := Moving.locations p' u
  have key := Layers.observe_flex_key b' pos shape ff rd loc
  have cipher := Layers.observe_flex_cipher b' pos shape ff rd loc
  let empty := fun z (_ : Nat) x ↦ Trials.eval (rowCount q N R z) (q z+1) (H z) x
    (fun _ _ _ ↦ false)
  exact ⟨key.single pos (unary_add' p.size.size (.const 1)) (fun _ ↦ Nat.succ_pos _) empty,
    cipher.single (p := p) b.time b.ok pos empty⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
