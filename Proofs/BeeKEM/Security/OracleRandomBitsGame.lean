module

public import Proofs.BeeKEM.Security.OracleRandomBitsRate
public import Proofs.BeeKEM.Security.OracleAtomicIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

open Batch.Path (Sources)
open Atomic (Key Cipher Output keyCost cipherCost outputCost)
open Single.Meter (serve)

variable {P : Suite} {n : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def keyGap (kg : Measure (Batch.Pair P)) (dk : Measure P.DK)
    (p : Program (Key P)) : ℝ :=
  p.gap ((kg.prod kg).prod dk) fun b c w ↦ (c (OneKey.Meter.challenge b w)).value

noncomputable def cipherGap (dk : Measure P.DK) (coins : Measure P.Coins)
    (p : Program (Cipher P)) : ℝ :=
  p.gap (dk.prod coins) fun b c w ↦ (serve c (Single.Meter.challenge b w.1 w.2)).value

noncomputable def outputGap (kg : Measure (Batch.Pair P)) (e : P.SK ↪ Bits n)
    (p : Program (Output P n)) : ℝ :=
  p.gap (kg.prod (uniform n)) fun b c w ↦ (c w.1.1 (if b then e w.1.2 else w.2)).value

variable {A : Nat → Type}

def Secure (rate : ∀ z, Program (A z) → ℝ) (price : ∀ z, A z → Nat → Prop)
    (allowed : Programs A → Prop) : Prop :=
  ∀ a, allowed a → Fast price a → UniformSmall (fun z k ↦ ENNReal.ofReal (rate z (a z k)))

variable {rate : ∀ z, Program (A z) → ℝ} {price : ∀ z, A z → Nat → Prop}
    {allowed : Programs A → Prop}

theorem Secure.mono {smaller : Programs A → Prop} (h : Secure rate price allowed)
    (sub : ∀ a, smaller a → allowed a) : Secure rate price smaller :=
  fun a ha ↦ h a (sub a ha)

theorem Secure.bound (h : Secure rate price allowed) {a : Programs A} (ok : allowed a)
    (timed : Fast price a) {p : Nat → Nat → ℝ}
    (le : ∀ z k, 1 ≤ k → p z k ≤ 2 * rate z (a z k)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal (p z k)) := by
  refine ((h a ok timed).mul_poly (PolyBound.const 2)).mono fun z k pos ↦ ?_
  apply (ENNReal.ofReal_le_ofReal (le z k pos)).trans
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

abbrev KeysClass (P : Nat → Suite) := Programs (fun z ↦ Key (P z)) → Prop
abbrev CipherClass (P : Nat → Suite) := Programs (fun z ↦ Cipher (P z)) → Prop
abbrev OutputClass (P : Nat → Suite) (bits : Nat → Nat) :=
  Programs (fun z ↦ Output (P z) (bits z)) → Prop

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

def HKR (H : KeysClass P) : Prop :=
  Secure (fun z ↦ keyGap (S z).pairs (S z).keys) (fun _ ↦ keyCost) H

def CPA (len : ∀ z, (P z).SK → Nat) (C : CipherClass P) : Prop :=
  Secure (fun z ↦ cipherGap (S z).keys (S z).coins) (fun z ↦ cipherCost (len z)) C

def Root (e : ∀ z, (P z).SK ↪ Bits (bits z)) (O : OutputClass P bits) : Prop :=
  Secure (fun z ↦ outputGap (S z).pairs (e z)) (fun _ ↦ outputCost) O

end Proofs.BeeKEM.Security.Oracle.RandomBits
