module

public import Proofs.BeeKEM.Security.OracleAtomicTagged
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

namespace Tagged

abbrev Certificate (P : Nat → Suite) (bits m q h Q : Nat → Nat) :=
  Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q

variable (cert : Certificate P bits m q h Q) (u : Nat → Nat)

def keys : KeysClass P := fun c ↦
  Compile.DerivedTests.Admitted cert u fun V ↦
    Compile.TaggedCost.OneTimed V u ∧
    ∃ k : Nat → Nat, (∀ z, 1 ≤ k z) ∧
      ∀ z, Shared (V z (k z)) (Plain.inputs m q h S bits z) (c z)

def ciphers : CipherClass P := fun c ↦
  Compile.DerivedTests.Admitted cert u fun V ↦
    Compile.TaggedCost.SingleTimed V u ∧
    ∃ k : Nat → Nat, (∀ z, 1 ≤ k z) ∧
      ∀ z, Encrypted (V z (k z)) (Plain.inputs m q h S bits z) (c z)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S cert u} {len : ∀ z, (P z).SK → Nat}
    {enc : ∀ z, (P z).DK → Bits (bits z)}

theorem tests
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (lengths : ∀ z x y, len z x = len z y)
    (hk : HKR S (keys S cert u)) (se : CPA S len (ciphers S cert u)) :
    Compile.DerivedTests S len cert u enc := by
  refine ⟨independent,uniformKey,lengths,?_,?_⟩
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

end Tagged

end Proofs.BeeKEM.Security.Oracle.Atomic
