module

public import Proofs.BeeKEM.Security.OracleAtomicOriginal
public import Proofs.BeeKEM.Security.CommonCostTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Atomic

open MeasureTheory
open scoped ENNReal

open IdealSecret Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Batch.Path (Sources)

variable {P : Nat → Suite} {bits m q h Q u : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

namespace Original

abbrev Certificate (P : Nat → Suite) (bits m q h Q : Nat → Nat) :=
  Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q

variable (cert : Certificate P bits m q h Q) (u : Nat → Nat)

def keys : KeysClass P := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.OneTimed V u ∧
    ∃ k : Nat → Nat, (∀ z, 1 ≤ k z) ∧
      ∀ z, Shared (V z (k z)) (Plain.inputs m q h S bits z) (c z)

def ciphers : CipherClass P := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.SingleTimed V u ∧
    ∃ k : Nat → Nat, (∀ z, 1 ≤ k z) ∧
      ∀ z, Encrypted (V z (k z)) (Plain.inputs m q h S bits z) (c z)

def outputs : OutputClass P bits := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.OutputTimed V u ∧
    ∃ k : Nat → Nat, (∀ z, 1 ≤ k z) ∧
      ∀ z, Out (V z (k z)) (Plain.inputs m q h S bits z) (c z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S cert u} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}

theorem tests
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (hk : HKR S (keys S cert u)) (se : CPA S len (ciphers S cert u))
    (out : Root S e (outputs S cert u)) :
    Compile.OriginalTests S len cert u e := by
  refine ⟨independent,lengths,?_,?_,?_⟩
  · rintro _ ⟨⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩,_⟩
    apply Secure.uniform hk
    intro k pos
    choose a src bound using fun z ↦ key (V z (k z)) (Plain.inputs m q h S bits z)
    refine ⟨a,⟨short,ph,pn,pu,D,V,fromV,timed,k,pos,src⟩,?_,bound⟩
    obtain ⟨b,pb,time⟩ := timed
    exact ⟨b,pb,fun z ↦ key_cost _ _ (src z) (time z (k z) (pos z))⟩
  · rintro _ ⟨⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩,_⟩
    apply Secure.uniform se
    intro k pos
    choose a src bound using fun z ↦ cipher (V z (k z)) (Plain.inputs m q h S bits z)
    refine ⟨a,⟨short,ph,pn,pu,D,V,fromV,timed,k,pos,src⟩,?_,bound⟩
    obtain ⟨b,pb,time⟩ := timed
    exact ⟨b,pb,fun z ↦ cipher_cost _ _ (src z) (time z (k z) (pos z)) (len z) (lengths z)⟩
  · rintro _ ⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩
    apply Secure.uniform out
    intro k pos
    choose a src bound using fun z ↦ output (V z (k z)) (Plain.inputs m q h S bits z)
      (independent z) (e z)
    refine ⟨a,⟨short,ph,pn,pu,D,V,fromV,timed,k,pos,src⟩,?_,bound⟩
    obtain ⟨b,pb,time⟩ := timed
    exact ⟨b,pb,fun z ↦ out_cost _ _ (src z) (time z (k z) (pos z))⟩

end Original

end Proofs.BeeKEM.Security.Oracle.Atomic
