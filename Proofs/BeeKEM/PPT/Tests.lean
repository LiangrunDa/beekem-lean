module

public import Proofs.BeeKEM.PPT.Core

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

abbrev KeyTests (P : Nat → Suite) := Unary.Tests (fun z ↦ Atomic.Key (P z))
abbrev CipherTests (P : Nat → Suite) := Unary.Tests (fun z ↦ Atomic.Cipher (P z))
abbrev OutputTests (P : Nat → Suite) (bits : Nat → Nat) :=
  Unary.Tests (fun z ↦ Atomic.Output (P z) (bits z))

variable (S : Setup P bits)

def flexDevice (T : Phase.Private.Tagged P bits m q σ r) :=
  flexDevices (D := (singleRow m q).flexBranch (Varying.positive q) S (flexView S T) false)
    (menu q (flexView S T)) ((singleRow m q).flexCode (Varying.positive q) S (flexView S T) false)

def rawDevice (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :=
  rawDevices (D := (singleRow m q).rawBranch (Varying.positive q) S (rawView S q A) false)
    (menu q (rawView S q A)) ((singleRow m q).rawCode (Varying.positive q) S (rawView S q A) false)

def flexKey (T : Phase.Private.Tagged P bits m q σ r) : KeyTests P :=
  Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T) (Unary.rangePos q)
    (RandomBits.Tagged.shared S.T (flexDevice S T))

def flexCipher (T : Phase.Private.Tagged P bits m q σ r) : CipherTests P :=
  Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (Unary.rangePos q) (RandomBits.Tagged.encrypted S.T (flexDevice S T))

def rawKey (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : KeyTests P :=
  Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T) (Unary.rangePos q)
    (RandomBits.Original.shared S.T (rawDevice S q A))

def rawCipher (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : CipherTests P :=
  Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (Unary.rangePos q) (RandomBits.Original.encrypted S.T (rawDevice S q A))

def rawRoot (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) : OutputTests P bits :=
  Unary.translate (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
    (Unary.rangePos q) (RandomBits.Original.exposed S.T (rawDevice S q A))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def KeySmall (a : KeyTests P) : Prop :=
  Negligible (fun z ↦ ENNReal.ofReal (RandomBits.keyGap (S.S z).pairs (S.S z).keys (a z)))

def CipherSmall (a : CipherTests P) : Prop :=
  Negligible (fun z ↦ ENNReal.ofReal (RandomBits.cipherGap (S.S z).keys (S.S z).coins (a z)))

def RootSmall (a : OutputTests P bits) : Prop :=
  Negligible (fun z ↦ ENNReal.ofReal (RandomBits.outputGap (S.S z).pairs (S.e z) (a z)))

variable {S} {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {u : Nat → Nat}

theorem flex_hkr (h : KeySmall S (flexKey S T)) :
    Unary.HKR S.S S.T q (RandomBits.Tagged.sharedClass S.T
      (Binary.flexClass (singleRow m q) (Varying.positive q) S (flexView S T) u)) := by
  rintro a ⟨v,⟨_,_,_,_,_,D,V,cert,_,rfl⟩,_,rfl⟩ _
  cases cert
  exact h

theorem flex_cpa (h : CipherSmall S (flexCipher S T)) :
    Unary.CPA S.S S.T q (Atomic.length P bits) (RandomBits.Tagged.encryptionClass S.T
      (Binary.flexClass (singleRow m q) (Varying.positive q) S (flexView S T) u)) := by
  rintro a ⟨v,⟨_,_,_,_,_,D,V,cert,_,rfl⟩,_,rfl⟩ _
  cases cert
  exact h

theorem raw_hkr (h : KeySmall S (rawKey S q A)) :
    Unary.HKR S.S S.T q (RandomBits.Original.sharedClass S.T
      (Binary.rawClass (singleRow m q) (Varying.positive q) S (rawView S q A) u)) := by
  rintro a ⟨v,⟨_,_,_,_,_,D,V,cert,_,rfl⟩,_,rfl⟩ _
  cases cert
  exact h

theorem raw_cpa (h : CipherSmall S (rawCipher S q A)) :
    Unary.CPA S.S S.T q (Atomic.length P bits) (RandomBits.Original.encryptionClass S.T
      (Binary.rawClass (singleRow m q) (Varying.positive q) S (rawView S q A) u)) := by
  rintro a ⟨v,⟨_,_,_,_,_,D,V,cert,_,rfl⟩,_,rfl⟩ _
  cases cert
  exact h

theorem raw_root (h : RootSmall S (rawRoot S q A)) :
    Unary.Root S.S S.T q S.e (RandomBits.Original.publicClass S.T
      (Binary.rawClass (singleRow m q) (Varying.positive q) S (rawView S q A) u)) := by
  rintro a ⟨v,⟨_,_,_,_,_,D,V,cert,_,rfl⟩,_,rfl⟩ _
  cases cert
  exact h

end Proofs.BeeKEM.Security.PPT
