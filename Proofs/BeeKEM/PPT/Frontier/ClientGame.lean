module

public import Proofs.BeeKEM.PPT.Frontier.ClientSteps

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

variable {ch : Channel P bits m} {hd : HostCode P m} {server : Server} {audit : Inspector}

namespace Ticket

variable {t : Ticket m q r L} {f : MapKey (P t.z) (bits t.z)}
    {π : t.PolicyCode P bits σ} {v : t.Scene P bits}
    {fmt : Format P bits m} {src : Word} {flex : Bool}
    {a : Driver} {bound limit : Nat → Nat} {coef deg : Nat} {e : σ t.z → Word}

theorem Audits.inspects
    (ok : t.Audits S f v fmt src c audit H) (π : t.PolicyCode P bits σ)
    (R : Mask (m t.z) (q t.z)) :
    t.Inspects c fmt audit H src (t.report S c f π v R) := by
  rw [report, ← Interaction.run_eq]
  exact ok.output R _ _ _ _ (t.round_host S f v R c π (q t.z+1))
    (t.round_bounds S f v R c π (q t.z+1)).1 _

theorem Audits.implements
    (ok : t.Audits S f v (hd.format ch q flex) src c audit H)
    (serve : ∀ R, t.Serves S f v R W (hd.format ch q flex) src server)
    (budget : server.Budget bound limit coef deg) (std : ch.Standard)
    (acts : Acts a (π v.tags).value (ch.request t.z) (t.login W ch flex v) (ch.response t.z)
      e (q t.z + 1) bound) :
    t.Implements S c f π v W (hd.format ch q flex) (server.protocol coef deg audit)
      (wrapDriver c a) H src :=
  ⟨ok.initial, fun N ↦ ⟨modeState e, (serve N).steps budget std c acts⟩, ok.inspects π⟩

end Ticket

def RawServer (p : Inputs S W m q r) (ch : Channel P bits m) (hd : HostCode P m) (u : Server) :
    Prop :=
  ∀ {L} (t : Ticket m q r L) ps side vs us R,
    t.Serves S (plain (S.e t.z)) ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩ R W
      (hd.format ch q false) (rawViewCode W t.z ps (p.reserve.code t.z side) vs us) u

def FlexServer (p : Inputs S W m q r) (ch : Channel P bits m) (hd : HostCode P m) (u : Server) :
    Prop :=
  ∀ {L} (t : Ticket m q r L) ps side aux vs keys R,
    t.Serves S (derived (S.enc t.z))
      ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ keys⟩ R W
      (hd.format ch q true) (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys) u

def RawAudit (p : Inputs S W m q r) (ch : Channel P bits m) (hd : HostCode P m)
    (u : Inspector) (H : Book m q L w) (c : Bool) : Prop :=
  ∀ (t : Ticket m q r L) ps side vs us,
    t.Audits S (plain (S.e t.z)) ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩
      (hd.format ch q false) (rawViewCode W t.z ps (p.reserve.code t.z side) vs us) c u H

def FlexAudit (p : Inputs S W m q r) (ch : Channel P bits m) (hd : HostCode P m)
    (u : Inspector) (H : Book m q L w) (c : Bool) : Prop :=
  ∀ (t : Ticket m q r L) ps side aux vs keys,
    t.Audits S (derived (S.enc t.z))
      ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ keys⟩
      (hd.format ch q true) (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys) c u H

theorem RawControl.protocol (client : RawControl ch q B) (std : ch.Standard)
    (host : RawServer p ch hd server) (check : RawAudit p ch hd audit H c) :
    RawProtocol p H B c := by
  obtain ⟨a,bound,time,poly,ok⟩ := client
  obtain ⟨limit,coef,deg,budget⟩ := server.budget poly
  refine ⟨server.protocol coef deg audit, hd.format ch q false, wrapDriver c a,
    wrapDriver_time c time, ?_⟩
  intro t ps side vs us
  obtain ⟨e,acts⟩ := ok t.z t.k t.a
  apply (check t ps side vs us).implements (e := e) (host t ps side vs us) budget std
  simp only [Ticket.original, Actor.fixed, Phase.Private.fix_eq]
  exact acts

theorem FlexControl.protocol (client : FlexControl ch W U) (std : ch.Standard)
    (host : FlexServer p ch hd server) (check : FlexAudit p ch hd audit H c) :
    FlexProtocol p H U c := by
  obtain ⟨a,bound,time,poly,ok⟩ := client
  obtain ⟨limit,coef,deg,budget⟩ := server.budget poly
  refine ⟨server.protocol coef deg audit, hd.format ch q true, wrapDriver c a,
    wrapDriver_time c time, ?_⟩
  intro t ps side aux vs keys
  obtain ⟨e,acts⟩ := ok t.z t.k t.a (Function.update (Derived.tags side.1.1.1) t.j aux)
  apply (check t ps side aux vs keys).implements (e := e) (host t ps side aux vs keys) budget std
  simp only [Ticket.tagged, Phase.Private.fix_eq]
  exact acts

variable {A : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}

theorem RawClient.protocol (client : RawClient ch q A) (std : ch.Standard)
    (host : RawServer p ch hd server) (check : RawAudit p ch hd audit H c) :
    RawProtocol p H (fun _ ↦ A) c :=
  client.control.protocol std host check

theorem FlexClient.protocol (client : FlexClient ch W T) (std : ch.Standard)
    (host : FlexServer p ch hd server) (check : FlexAudit p ch hd audit H c) :
    FlexProtocol p H (fun _ ↦ T) c :=
  client.control.protocol std host check

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
