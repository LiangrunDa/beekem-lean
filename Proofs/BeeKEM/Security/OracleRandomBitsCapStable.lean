module

public import Proofs.BeeKEM.Security.OracleRandomBitsCap
public import Proofs.BeeKEM.Security.PhaseCostCap

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

def clipped (q : Nat → Nat) (z k : Nat) := Phase.cap (q z + 1) k

theorem clipped_pos (q : Nat → Nat) (z : Nat) {k : Nat} (pos : 1 ≤ k) : 1 ≤ clipped q z k :=
  Phase.cap_pos _ pos

theorem clipped_le (q : Nat → Nat) (z k : Nat) : clipped q z k ≤ q z + 2 :=
  Phase.cap_le _ _

variable {P : Nat → Suite} {bits m q h Q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {T : Primitive P} {u : Nat → Nat}
variable {cut : Nat → Nat → Nat}

namespace Original

def Stable (cert : Atomic.Original.Certificate P bits m q h Q) (cut : Nat → Nat → Nat) : Prop :=
  ∀ {D V}, cert D V → ∀ z k, 1 ≤ k → D z k = D z (cut z k)

variable {cert : Atomic.Original.Certificate P bits m q h Q}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem Stable.keys (stable : Stable cert cut) {a : Programs (fun z ↦ Atomic.Key (P z))}
    (admit : keys T cert u a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK} :
    keyGap kg dk (a z k) = keyGap kg dk (a z (cut z k)) := by
  obtain ⟨_,_,_,_,D,V,ok,_,rfl⟩ := admit
  exact key_same V (stable ok z k pos)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem Stable.ciphers (stable : Stable cert cut) {a : Programs (fun z ↦ Atomic.Cipher (P z))}
    (admit : ciphers T cert u a) (z k : Nat) (pos : 1 ≤ k)
    {dk : Measure (P z).DK} {coins : Measure (P z).Coins} :
    cipherGap dk coins (a z k) = cipherGap dk coins (a z (cut z k)) := by
  obtain ⟨_,_,_,_,D,V,ok,_,rfl⟩ := admit
  exact cipher_same V (stable ok z k pos)

omit [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Stable.outputs (stable : Stable cert cut) {a : Programs (fun z ↦ Atomic.Output (P z) (bits z))}
    (admit : outputs T cert u a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {e : (P z).SK ↪ Bits (bits z)} :
    outputGap kg e (a z k) = outputGap kg e (a z (cut z k)) := by
  obtain ⟨_,_,_,_,D,V,ok,_,rfl⟩ := admit
  exact output_same V (stable ok z k pos)

end Original

namespace Tagged

def Stable (cert : Atomic.Tagged.Certificate P bits m q h Q) (cut : Nat → Nat → Nat) : Prop :=
  ∀ {D V}, cert D V → ∀ z k, 1 ≤ k → D z k = D z (cut z k)

variable {cert : Atomic.Tagged.Certificate P bits m q h Q}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem Stable.keys (stable : Stable cert cut) {a : Programs (fun z ↦ Atomic.Key (P z))}
    (admit : keys T cert u a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK} :
    keyGap kg dk (a z k) = keyGap kg dk (a z (cut z k)) := by
  obtain ⟨_,_,_,_,D,V,ok,_,rfl⟩ := admit
  exact key_same V (stable ok z k pos)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem Stable.ciphers (stable : Stable cert cut) {a : Programs (fun z ↦ Atomic.Cipher (P z))}
    (admit : ciphers T cert u a) (z k : Nat) (pos : 1 ≤ k)
    {dk : Measure (P z).DK} {coins : Measure (P z).Coins} :
    cipherGap dk coins (a z k) = cipherGap dk coins (a z (cut z k)) := by
  obtain ⟨_,_,_,_,D,V,ok,_,rfl⟩ := admit
  exact cipher_same V (stable ok z k pos)

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
