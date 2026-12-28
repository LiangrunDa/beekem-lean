module

public import Proofs.BeeKEM.PPT.Frontier.Layout
public import Proofs.BeeKEM.PPT.Frontier.WrapRead
public import Proofs.BeeKEM.PPT.Frontier.WrapCipher
public import Proofs.BeeKEM.PPT.Frontier.Main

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

open Live.Wide.Select.Common Oracle
variable {Q : Nat → Nat}

def FlexWork (p : Inputs S W m q r) (pos : ComputableInPolyTime Q encUnary encNat)
    {D : Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    (V : Flex.Machine.Devices D) : Prop :=
  KeyWork (p.flexKey pos) (Wire.keyInput S W frame)
    (fun z k x ↦ Flex.Machine.queryOne (V z k) x.1 x.2.1 x.2.2) ∧
  CipherWork (p.flexCipher pos) S W.ciphertext
    (fun z k x ↦ Flex.Machine.queryCipher (V z k) x.1 x.2.1 x.2.2)

def RawWork (p : Inputs S W m q r) (pos : ComputableInPolyTime Q encUnary encNat)
    {D : Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    (V : Compile.Original.Devices D) : Prop :=
  KeyWork (p.rawKey pos) (Wire.keyInput S W frame)
    (fun z k x ↦ Raw.Machine.queryOne (V z k) x.1 x.2.1 x.2.2) ∧
  CipherWork (p.rawCipher pos) S W.ciphertext
    (fun z k x ↦ Raw.Machine.queryCipher (V z k) x.1 x.2.1 x.2.2) ∧
  RootWork (p.publicSamples pos) (W.rootInput bits frame)
    (fun z k x y b ↦ Raw.Machine.out (V z k) (x.2,y,b) x.1)

variable (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include p hk se ph room small

theorem secure_tagged (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
    (work : FlexWork p p.size.slotCount (flexDevice S T)) : FlexSecure hh S T :=
  tagged p.size p.good hk se ph room small only
    ⟨work.1.compile,work.2.compile (pad_time p.size p.good)⟩

theorem secure_original (out : Root S W)
    (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
    (work : RawWork p p.size.slotCount (rawDevice S q A)) : RawSecure hh S A q :=
  original p.size p.good hk se ph room small out only
    ⟨work.1.compile,work.2.1.compile (pad_time p.size p.good),work.2.2.compile⟩

end Proofs.BeeKEM.Security.PPT.Frontier
