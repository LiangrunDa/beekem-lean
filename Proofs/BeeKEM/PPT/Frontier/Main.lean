module

public import Proofs.BeeKEM.PPT.Frontier.Accept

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

def FlexCode (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  KeyBody (Wire.keyInput S W frame) (Oracle.RandomBits.Tagged.shared S.T (flexDevice S T)) ∧
    CipherBody S W.ciphertext (Oracle.RandomBits.Tagged.encrypted S.T (flexDevice S T))

def RawCode (S : Setup P bits) (W : Wire P) (q : Nat → Nat)
    (A : Phase.Private.Original P bits m σ r) : Prop :=
  KeyBody (Wire.keyInput S W frame) (Oracle.RandomBits.Original.shared S.T (rawDevice S q A)) ∧
    CipherBody S W.ciphertext (Oracle.RandomBits.Original.encrypted S.T (rawDevice S q A)) ∧
    RootBody (W.rootInput bits frame) (Oracle.RandomBits.Original.exposed S.T (rawDevice S q A))

variable (size : Sizes S m q r) (alg : Algorithms S W C)
    (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include size alg hk se ph room small

theorem tagged (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
    (exec : FlexCode S W T) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact flex_security (bounded size.members) (bounded size.queries) ph room small only
    (indexed_key (key_windows size alg hk exec.1))
    (indexed_cipher (cipher_windows size alg se exec.2))

theorem original (out : Root S W)
    (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
    (exec : RawCode S W q A) : RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact raw_security (bounded size.members) (bounded size.queries) ph room small only
    (indexed_key (key_windows size alg hk exec.1))
    (indexed_cipher (cipher_windows size alg se exec.2.1))
    (indexed_root (root_windows size alg out exec.2.2))

end Proofs.BeeKEM.Security.PPT.Frontier
