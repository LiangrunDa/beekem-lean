module

public import Proofs.BeeKEM.Security.OracleRandomBitsCapStable
public import Proofs.BeeKEM.Security.OracleRandomBitsIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.Meter (Generator Primitive)
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h Q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {T : Primitive P}
variable {ι : Type*} {cut : Nat → Nat → Nat}

namespace Original

def Directory (F : ι → Atomic.Original.Entry P bits) (cut : Nat → Nat → Nat) : Prop :=
  ∀ i, Stable (F i).cert cut

variable {F : ι → Atomic.Original.Entry P bits}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem Directory.shared (stable : Directory F cut)
    {a : Programs (fun z ↦ Atomic.Key (P z))}
    (admit : sharedClass T F a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK} :
    keyGap kg dk (a z k) = keyGap kg dk (a z (cut z k)) := by
  obtain ⟨i,ok⟩ := admit
  exact Stable.keys (stable i) ok z k pos

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem Directory.encryption (stable : Directory F cut)
    {a : Programs (fun z ↦ Atomic.Cipher (P z))}
    (admit : encryptionClass T F a) (z k : Nat) (pos : 1 ≤ k)
    {dk : Measure (P z).DK} {coins : Measure (P z).Coins} :
    cipherGap dk coins (a z k) = cipherGap dk coins (a z (cut z k)) := by
  obtain ⟨i,ok⟩ := admit
  exact Stable.ciphers (stable i) ok z k pos

omit [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem Directory.publicOutput (stable : Directory F cut)
    {a : Programs (fun z ↦ Atomic.Output (P z) (bits z))}
    (admit : publicClass T F a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {e : (P z).SK ↪ Bits (bits z)} :
    outputGap kg e (a z k) = outputGap kg e (a z (cut z k)) := by
  obtain ⟨i,ok⟩ := admit
  exact Stable.outputs (stable i) ok z k pos

end Original

namespace Tagged

def Directory (F : ι → Atomic.Tagged.Entry P bits) (cut : Nat → Nat → Nat) : Prop :=
  ∀ i, Stable (F i).cert cut

variable {F : ι → Atomic.Tagged.Entry P bits}

omit [∀ z, MeasurableSpace (P z).Coins] in
theorem Directory.shared (stable : Directory F cut)
    {a : Programs (fun z ↦ Atomic.Key (P z))}
    (admit : sharedClass T F a) (z k : Nat) (pos : 1 ≤ k)
    {kg : Measure (Batch.Pair (P z))} {dk : Measure (P z).DK} :
    keyGap kg dk (a z k) = keyGap kg dk (a z (cut z k)) := by
  obtain ⟨i,ok⟩ := admit
  exact Stable.keys (stable i) ok z k pos

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK] in
theorem Directory.encryption (stable : Directory F cut)
    {a : Programs (fun z ↦ Atomic.Cipher (P z))}
    (admit : encryptionClass T F a) (z k : Nat) (pos : 1 ≤ k)
    {dk : Measure (P z).DK} {coins : Measure (P z).Coins} :
    cipherGap dk coins (a z k) = cipherGap dk coins (a z (cut z k)) := by
  obtain ⟨i,ok⟩ := admit
  exact Stable.ciphers (stable i) ok z k pos

end Tagged

end Proofs.BeeKEM.Security.Oracle.RandomBits
