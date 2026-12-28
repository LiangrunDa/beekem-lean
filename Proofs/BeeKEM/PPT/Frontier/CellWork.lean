module

public import Proofs.BeeKEM.PPT.Frontier.Input
public import Proofs.BeeKEM.PPT.Frontier.Paths
public import Proofs.BeeKEM.PPT.Frontier.Averaged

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

def RawUniform (p : Inputs S W m q r) (H : Book m q L w)
    (B : Nat → Phase.Private.Original P bits m σ r) (c : Bool) :=
  ∃ f, ComputableInPolyTime f cellEncoding encBool ∧ ReadsRaw p H B c f

def FlexUniform (p : Inputs S W m q r) (H : Book m q L w)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool) :=
  ∃ f, ComputableInPolyTime f cellEncoding encBool ∧ ReadsFlex p H U c f

theorem RawUniform.compile (ok : RawUniform p H B c) (b : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    RawWork p (p.size.positions rows) (auditRaw H S B c) := by
  obtain ⟨f,hf,h⟩ := ok
  exact rawWork b _ (rawPlan_shape H S B c) (hf.comp (prepare_time p.size rows))
    h.read (auditRaw H S B c)

theorem FlexUniform.compile (ok : FlexUniform p H U c) (b : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    FlexWork p (p.size.positions rows) (auditFlex H S U c) := by
  obtain ⟨f,hf,h⟩ := ok
  exact flexWork b _ (flexPlan_shape H S U c) (hf.comp (prepare_time p.size rows))
    h.read (auditFlex H S U c)

theorem RawUniform.listed (ok : RawUniform p H B false) (b : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    RawWork p (p.size.positions rows) (listedRaw H S B) := ok.compile b rows

theorem FlexUniform.listed (ok : FlexUniform p H U false) (b : Boxes p)
    (rows : ComputableInPolyTime L encUnary encUnary) :
    FlexWork p (p.size.positions rows) (listedFlex H S U) := ok.compile b rows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
