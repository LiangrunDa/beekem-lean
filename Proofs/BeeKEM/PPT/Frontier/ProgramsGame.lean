module

public import Proofs.BeeKEM.PPT.Frontier.Protocol

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

open Pack (Input)
open Pack.Keyed (Policy)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Guarded (stagePlayer)

def RawProtocol (p : Inputs S W m q r) (H : Book m q L w)
    (B : Nat → Phase.Private.Original P bits m σ r) (c : Bool) : Prop :=
  ∃ (u : Protocol) (fmt : Format P bits m) (a : Driver), a.Time ∧
    ∀ (t : Ticket m q r L) ps side vs us,
      t.Implements S c (plain (S.e t.z)) (t.original B)
        ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩ W fmt u a H
        (rawViewCode W t.z ps (p.reserve.code t.z side) vs us)

def FlexProtocol (p : Inputs S W m q r) (H : Book m q L w)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool) : Prop :=
  ∃ (u : Protocol) (fmt : Format P bits m) (a : Driver), a.Time ∧
    ∀ (t : Ticket m q r L) ps side aux vs keys,
      t.Implements S c (derived (S.enc t.z)) (t.tagged U)
        ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ keys⟩ W fmt u a H
        (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys)

theorem RawProtocol.uniform (ok : RawProtocol p H B c) : RawUniform p H B c := by
  obtain ⟨u,fmt,a,time,ok⟩ := ok
  refine Desk.Raw.uniform (d := u.desk a) ?_ (u.time time)
  intro t ps side vs us
  rw [← t.stage_original]
  exact (ok t ps side vs us).runs.valid

theorem FlexProtocol.uniform (ok : FlexProtocol p H U c) : FlexUniform p H U c := by
  obtain ⟨u,fmt,a,time,ok⟩ := ok
  refine Desk.Flex.uniform (d := u.desk a) ?_ (u.time time)
  intro t ps side aux vs keys
  rw [← t.stage_tagged]
  exact (ok t ps side aux vs keys).runs.valid

theorem RawProtocol.work (ok : RawProtocol p H B c) (box : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    RawWork p (p.size.positions rows) (auditRaw H S B c) :=
  ok.uniform.compile box rows

theorem FlexProtocol.work (ok : FlexProtocol p H U c) (box : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    FlexWork p (p.size.positions rows) (auditFlex H S U c) :=
  ok.uniform.compile box rows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
