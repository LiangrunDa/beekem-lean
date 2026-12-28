module

public import Proofs.BeeKEM.Security.OracleUnaryReduction
public import Proofs.BeeKEM.Security.OracleUnaryMachines
public import Proofs.BeeKEM.Security.OracleRoundTripGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

open Batch.Path (Sources)
open Live.Phase.Learning.Meter (Primitive)
open Atomic (Key Cipher Output keyCost cipherCost outputCost)

variable {P : Nat → Suite} {bits q : Nat → Nat}

theorem rangePos (q : Nat → Nat) (z : Nat) : 0 < q z + 2 := Nat.succ_pos _

def keyGen (T : Primitive P) (z : Nat) : Generator (RoundTrip.TrialInput (P z)) :=
  ((T.pairs z).both (T.pairs z)).both (T.keys z)

def cipherGen (T : Primitive P) (z : Nat) : Generator ((P z).DK × (P z).Coins) :=
  (T.keys z).both (T.coins z)

def outputGen (T : Primitive P) (bits : Nat → Nat) (z : Nat) :
    Generator (Batch.Pair (P z) × Bits (bits z)) :=
  (T.pairs z).both (bitsOf (bits z))

def shared (T : Primitive P) (q : Nat → Nat) (H : KeysClass P) :
    Tests (fun z ↦ Key (P z)) → Prop :=
  image (fun z ↦ key (P z)) (keyGen T) (rangePos q) H

def encrypted (T : Primitive P) (q : Nat → Nat)
    (len : ∀ z, (P z).SK → Nat) (C : CipherClass P) : Tests (fun z ↦ Cipher (P z)) → Prop :=
  image (fun z ↦ cipher (len z)) (cipherGen T) (rangePos q) C

def published (T : Primitive P) (q : Nat → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (O : OutputClass P bits) :
    Tests (fun z ↦ Output (P z) (bits z)) → Prop :=
  image (fun z ↦ output (e z)) (outputGen T bits) (rangePos q) O

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def HKR (S : ∀ z, Sources (P z) Unit) (T : Primitive P) (q : Nat → Nat) (H : KeysClass P) : Prop :=
  Secure (fun z ↦ keyGap (S z).pairs (S z).keys) (fun _ ↦ keyCost) (shared T q H)

def CPA (S : ∀ z, Sources (P z) Unit) (T : Primitive P) (q : Nat → Nat)
    (len : ∀ z, (P z).SK → Nat) (C : CipherClass P) : Prop :=
  Secure (fun z ↦ cipherGap (S z).keys (S z).coins) (fun z ↦ cipherCost (len z)) (encrypted T q len C)

def Root (S : ∀ z, Sources (P z) Unit) (T : Primitive P) (q : Nat → Nat)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (O : OutputClass P bits) : Prop :=
  Secure (fun z ↦ outputGap (S z).pairs (e z)) (fun _ ↦ outputCost) (published T q e O)

variable {T : Primitive P} {e : ∀ z, (P z).SK ↪ Bits (bits z)} {H : KeysClass P}

theorem add_checker
    (cap : Stabilizes (fun z ↦ keyGap (S z).pairs (S z).keys) (fun z ↦ q z + 2) H) :
    Stabilizes (fun z ↦ keyGap (S z).pairs (S z).keys)
      (fun z ↦ q z + 2) (RoundTrip.includeTest T e H) := by
  rintro v (rfl|used) z k pos
  · exact ⟨1,le_rfl,Nat.succ_pos _,rfl⟩
  · exact cap _ used z k pos

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (pq : PolyBound q) (tape : T.Fast) (law : T.Law S)
include pq tape law

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem HKR.full
    (cap : Stabilizes (fun z ↦ keyGap (S z).pairs (S z).keys) (fun z ↦ q z + 2) H)
    (secure : HKR S T q H) : RandomBits.HKR S H :=
  recover (M := fun z ↦ key (P z)) (G := keyGen T)
    (fun z ↦ ((S z).pairs.prod (S z).pairs).prod (S z).keys)
    (rangePos q) (pq.add (PolyBound.const 2))
    (fun z ↦ Generator.law_both _ _
      (Generator.law_both _ _ (law.pairs z) (law.pairs z)) (law.keys z))
    ((tape.pairs.both tape.pairs).both tape.keys) (PolyBound.const 12) cap secure

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem CPA.full {C : CipherClass P} {len : ∀ z, (P z).SK → Nat}
    (cap : Stabilizes (fun z ↦ cipherGap (S z).keys (S z).coins) (fun z ↦ q z + 2) C)
    (secure : CPA S T q len C) : RandomBits.CPA S len C :=
  recover (M := fun z ↦ cipher (len z)) (G := cipherGen T)
    (fun z ↦ (S z).keys.prod (S z).coins)
    (rangePos q) (pq.add (PolyBound.const 2))
    (fun z ↦ Generator.law_both _ _ (law.keys z) (law.coins z))
    (tape.keys.both tape.coins) (PolyBound.const 12) cap secure

omit [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem Root.full {O : OutputClass P bits} (pb : PolyBound bits)
    (cap : Stabilizes (fun z ↦ outputGap (S z).pairs (e z)) (fun z ↦ q z + 2) O)
    (secure : Root S T q e O) : RandomBits.Root S e O :=
  recover (M := fun z ↦ output (e z)) (G := outputGen T bits)
    (fun z ↦ (S z).pairs.prod (uniform (bits z)))
    (rangePos q) (pq.add (PolyBound.const 2))
    (fun z ↦ Generator.law_both _ _ (law.pairs z) (bits_law _))
    (tape.pairs.both (bits_fast pb)) (pb.add (PolyBound.const 12)) cap secure

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
