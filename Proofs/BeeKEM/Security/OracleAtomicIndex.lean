module

public import Proofs.BeeKEM.Security.OracleAtomicOriginalTests
public import Proofs.BeeKEM.Security.OracleAtomicTaggedTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

open IdealSecret Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Batch.Path (Sources)

variable {ι : Type*} {P : Nat → Suite} {bits m q h Q : Nat → Nat}

def length (P : Nat → Suite) (bits : Nat → Nat) : ∀ z, (P z).SK → Nat := fun z _ ↦ bits z

namespace Original

structure Entry (P : Nat → Suite) (bits : Nat → Nat) where
  m : Nat → Nat
  q : Nat → Nat
  h : Nat → Nat
  slots : Nat → Nat
  cert : Certificate P bits m q h slots
  price : Nat → Nat

def entry (cert : Certificate P bits m q h Q) (price : Nat → Nat) : Entry P bits :=
  ⟨m,q,h,Q,cert,price⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (F : ι → Entry P bits)

def sharedClass : KeysClass P :=
  fun c ↦ ∃ i, keys S (F i).cert (F i).price c

def encryptionClass : CipherClass P :=
  fun c ↦ ∃ i, ciphers S (F i).cert (F i).price c

def publicClass : OutputClass P bits :=
  fun c ↦ ∃ i, outputs S (F i).cert (F i).price c

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S F} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

theorem at_entry
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (hk : HKR S (sharedClass S F)) (se : CPA S (length P bits) (encryptionClass S F))
    (out : Root S e (publicClass S F))
    (i : ι) :
    Compile.OriginalTests S (length P bits) (F i).cert (F i).price e :=
  tests independent (fun _ _ _ ↦ rfl)
    (Secure.mono hk (fun _ a ↦ ⟨i,a⟩)) (Secure.mono se (fun _ a ↦ ⟨i,a⟩))
    (Secure.mono out (fun _ a ↦ ⟨i,a⟩))

end Original

namespace Tagged

structure Entry (P : Nat → Suite) (bits : Nat → Nat) where
  m : Nat → Nat
  q : Nat → Nat
  h : Nat → Nat
  slots : Nat → Nat
  cert : Certificate P bits m q h slots
  price : Nat → Nat

def entry (cert : Certificate P bits m q h Q) (price : Nat → Nat) : Entry P bits :=
  ⟨m,q,h,Q,cert,price⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (F : ι → Entry P bits)

def sharedClass : KeysClass P :=
  fun c ↦ ∃ i, keys S (F i).cert (F i).price c

def encryptionClass : CipherClass P :=
  fun c ↦ ∃ i, ciphers S (F i).cert (F i).price c

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S F} {enc : ∀ z, (P z).DK → Bits (bits z)}

theorem at_entry
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (hk : HKR S (sharedClass S F)) (se : CPA S (length P bits) (encryptionClass S F))
    (i : ι) :
    Compile.DerivedTests S (length P bits) (F i).cert (F i).price enc :=
  tests independent uniformKey (fun _ _ _ ↦ rfl)
    (Secure.mono hk (fun _ a ↦ ⟨i,a⟩)) (Secure.mono se (fun _ a ↦ ⟨i,a⟩))

end Tagged

end Proofs.BeeKEM.Security.Oracle.Atomic
