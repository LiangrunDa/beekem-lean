module

public import Proofs.BeeKEM.Security.OracleAtomicFamily
public import Proofs.BeeKEM.Security.OracleOneKeyCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

open Cost (Tick)
open IdealSecret
open Batch.Path (Sources)
open OneKey.Meter (Input)
open Single.Meter (Once serve)

variable {P : Suite} {n : Nat}

abbrev Key (P : Suite) := Input P → Tick Bool
abbrev Cipher (P : Suite) := Tick (Once P)
abbrev Output (P : Suite) (n : Nat) := P.PK → Bits n → Tick Bool

def keyCost (c : Key P) (b : Nat) : Prop := ∀ y, (c y).steps ≤ b

def cipherCost (len : P.SK → Nat) (c : Cipher P) (b : Nat) : Prop :=
  (∀ send, (serve c send).steps ≤ b) ∧
  ∀ l r f, c.value = .ask l r f → len l = len r

def outputCost (c : Output P n) (b : Nat) : Prop := ∀ pk u, (c pk u).steps ≤ b

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def keyGap (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (c : Key P) : ℝ :=
  gap ((kg.prod kg).prod dk) fun b w ↦ (c (OneKey.Meter.challenge b w)).value

noncomputable def cipherGap (dk : Measure P.DK) (coins : Measure P.Coins) (c : Cipher P) : ℝ :=
  gap (dk.prod coins) fun b w ↦ (serve c (Single.Meter.challenge b w.1 w.2)).value

noncomputable def outputGap (kg : Measure (Batch.Pair P)) (e : P.SK ↪ Bits n)
    (c : Output P n) : ℝ :=
  gap (kg.prod (uniform n)) fun b w ↦ (c w.1.1 (if b then e w.1.2 else w.2)).value

section Family

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev KeysClass (P : Nat → Suite) := Class (fun z ↦ Key (P z))
abbrev CipherClass (P : Nat → Suite) := Class (fun z ↦ Cipher (P z))
abbrev OutputClass (P : Nat → Suite) (bits : Nat → Nat) :=
  Class (fun z ↦ Output (P z) (bits z))

variable (S : ∀ z, Sources (P z) Unit)

def HKR (H : KeysClass P) : Prop :=
  Secure (fun z ↦ keyGap (S z).pairs (S z).keys) (fun _ ↦ keyCost) H

def CPA (len : ∀ z, (P z).SK → Nat) (C : CipherClass P) : Prop :=
  Secure (fun z ↦ cipherGap (S z).keys (S z).coins) (fun z ↦ cipherCost (len z)) C

def Root (e : ∀ z, (P z).SK ↪ Bits (bits z)) (O : OutputClass P bits) : Prop :=
  Secure (fun z ↦ outputGap (S z).pairs (e z)) (fun _ ↦ outputCost) O

end Family

end Proofs.BeeKEM.Security.Oracle.Atomic
