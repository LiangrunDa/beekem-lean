module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)
open Layers (Seat cellEnc)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {σ : Nat → Type} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

private def first (q : Nat → Nat) (z : Nat) :
    Fin (Moving.size (fun _ ↦ 1) (Varying.height q) z) :=
  ⟨0,Nat.mul_pos Nat.one_pos (Nat.succ_pos _)⟩

theorem raw_run (b : Boxes p) (client : RawControl (channel S W m) q B) :
    ∃ f, ComputableInPolyTime f (encProd cellEnc profileEncoding) encBits ∧
      ∀ (t : Seat m q r)
        (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
        (side : Plain.Tapes P bits m q (Varying.height q) t.z)
        (vs : Fin (Varying.height q t.z) → Version (P t.z))
        (keys : Fin (Varying.height q t.z) → Bits (bits t.z))
        (R : Levels.Profile (m t.z) (q t.z)),
        let w := rawViewCode W t.z ps (p.reserve.code t.z side) vs keys
        let v : t.Scene P bits := ⟨ps,side,Derived.tags side.1.1.1,vs,keys⟩
        f (Layers.address (L := fun _ ↦ 1) t 0 w, profileCode R) =
          reportCode (q t.z) (Moving.recordAt t S false v (t.original B) R) := by
  obtain ⟨a,bound,time,poly,ok⟩ := client
  obtain ⟨space,fast,le⟩ := Layers.polynomial_space p b false
  let srv : Server := ⟨Layers.system p b false,Layers.system_time p b false,space,fast⟩
  obtain ⟨_,c,d,budget⟩ := srv.budget poly
  refine ⟨Moving.run (srv.session c d) a,Moving.run_time _ time,?_⟩
  intro t ps side vs keys R
  obtain ⟨e,acts⟩ := ok t.z t.k t.a
  have eq := Moving.run_value (π := t.original B) (D := a) (e := e) (first q t.z)
    (fun R ↦ (Layers.Scene.raw p t ps side vs keys R).serves b fast le)
    budget (by simpa only [Ticket.original, Actor.fixed, Phase.Private.fix_eq] using! acts) R
  exact eq

theorem flex_run (b : Boxes p) (client : FlexControl (channel S W m) W U) :
    ∃ f, ComputableInPolyTime f (encProd cellEnc profileEncoding) encBits ∧
      ∀ (t : Seat m q r)
        (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
        (side : Plain.Tapes P bits m q (Varying.height q) t.z) (aux : (P t.z).PK)
        (vs : Fin (Varying.height q t.z) → Version (P t.z))
        (keys : Fin (Varying.height q t.z) → (P t.z).DK)
        (R : Levels.Profile (m t.z) (q t.z)),
        let w := flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys
        let v : t.Scene P bits :=
          ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ keys⟩
        f (Layers.address (L := fun _ ↦ 1) t 0 w, profileCode R) =
          reportCode (q t.z) (Moving.recordAt t S true v (t.tagged U) R) := by
  obtain ⟨a,bound,time,poly,ok⟩ := client
  obtain ⟨space,fast,le⟩ := Layers.polynomial_space p b true
  let srv : Server := ⟨Layers.system p b true,Layers.system_time p b true,space,fast⟩
  obtain ⟨_,c,d,budget⟩ := srv.budget poly
  refine ⟨Moving.run (srv.session c d) a,Moving.run_time _ time,?_⟩
  intro t ps side aux vs keys R
  obtain ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
  have eq := Moving.run_value (π := t.tagged U) (D := a) (e := e) (first q t.z)
    (fun R ↦ (Layers.Scene.flexible p t ps side aux vs keys R).serves b fast le)
    budget (by simpa only [Ticket.tagged, Phase.Private.fix_eq] using! acts) R
  exact eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
