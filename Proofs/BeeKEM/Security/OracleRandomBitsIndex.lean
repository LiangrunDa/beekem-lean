module

public import Proofs.BeeKEM.Security.OracleRandomBitsOriginalTests
public import Proofs.BeeKEM.Security.OracleRandomBitsTaggedTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.Meter (Fair Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h N Q : Nat → Nat}
open Live.Wide.Select.Common
variable {ι : Type*}

namespace Original

open Atomic.Original (Entry)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} (T : Primitive P) (F : ι → Entry P bits)

def sharedClass : KeysClass P :=
  fun c ↦ ∃ i, keys T (F i).cert (F i).price c

def encryptionClass : CipherClass P :=
  fun c ↦ ∃ i, ciphers T (F i).cert (F i).price c

def publicClass : OutputClass P bits :=
  fun c ↦ ∃ i, outputs T (F i).cert (F i).price c

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T F} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

theorem at_entry
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (hk : HKR S (sharedClass T F)) (se : CPA S (Atomic.length P bits) (encryptionClass T F))
    (out : Root S e (publicClass T F))
    (i : ι) (ready : T.Fast) (law : T.Law S) (pb : PolyBound bits)
    (pm : PolyBound (F i).m) (pq : PolyBound (F i).q) :
    Compile.OriginalTests S (Atomic.length P bits) (F i).cert (F i).price e :=
  tests ready pb pm pq law independent (fun _ _ _ ↦ rfl)
    (Secure.mono hk (fun _ a ↦ ⟨i,a⟩)) (Secure.mono se (fun _ a ↦ ⟨i,a⟩))
    (Secure.mono out (fun _ a ↦ ⟨i,a⟩))

end Original

namespace Tagged

open Atomic.Tagged (Entry)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} (T : Primitive P) (F : ι → Entry P bits)

def sharedClass : KeysClass P :=
  fun c ↦ ∃ i, keys T (F i).cert (F i).price c

def encryptionClass : CipherClass P :=
  fun c ↦ ∃ i, ciphers T (F i).cert (F i).price c

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T F} {enc : ∀ z, (P z).DK → Bits (bits z)}

theorem at_entry
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (hk : HKR S (sharedClass T F)) (se : CPA S (Atomic.length P bits) (encryptionClass T F))
    (i : ι) (ready : T.Fast) (law : T.Law S) (pb : PolyBound bits)
    (pm : PolyBound (F i).m) (pq : PolyBound (F i).q) :
    Compile.DerivedTests S (Atomic.length P bits) (F i).cert (F i).price enc :=
  tests ready pb pm pq law independent uniformKey (fun _ _ _ ↦ rfl)
    (Secure.mono hk (fun _ a ↦ ⟨i,a⟩)) (Secure.mono se (fun _ a ↦ ⟨i,a⟩))

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
