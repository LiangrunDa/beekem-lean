module

public import Proofs.BeeKEM.PPT.Frontier.Books
public import Proofs.BeeKEM.PPT.Ideal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {C : Local}
    {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {hh : ∀ z, 0 < h z}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Phase.Private.Window
variable {L w : Nat → Nat} (p : Inputs S W m q r)
    (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (H : Book m q L w) (rows : ComputableInPolyTime L encUnary encUnary)
include p hk se ph room small

theorem ideal_tagged
    (work : ∀ b, FlexWork p (p.size.positions rows) (auditFlex H S (Last.tagOnly T) b))
    (test : H.FlexMostly (Varying.positive q) S r T) :
    FlexSecure hh S T :=
  ideal_flex (bounded p.size.members) (bounded p.size.queries) ph room small H (bounded rows)
    (fun b ↦ (work b).gaps hk se) test

theorem ideal_original (out : Root S W)
    (work : ∀ b, RawWork p (p.size.positions rows) (auditRaw H S (Last.plainOnly q A) b))
    (test : H.RawMostly (Varying.positive q) S r A) :
    RawSecure hh S A q :=
  ideal_raw (bounded p.size.members) (bounded p.size.queries) ph room small H (bounded rows)
    (fun b ↦ (work b).gaps hk se out) test

end Proofs.BeeKEM.Security.PPT.Frontier
