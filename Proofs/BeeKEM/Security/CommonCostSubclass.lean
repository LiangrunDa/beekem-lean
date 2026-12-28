module

public import Proofs.BeeKEM.Security.CommonCostTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open IdealSecret Batch.Path

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q unit : Nat → Nat}

theorem OriginalTests.include_cert
    {C D : Original.Certificate P W n h N Q}
    {T : ∀ {F : Direct.Plans P W n h N Q}, Original.Devices F → Prop}
    (sub : ∀ F V, C F V → D F V) (yes : OriginalTests.Admitted C unit T) :
    OriginalTests.Admitted D unit T := by
  obtain ⟨q,a,b,c,F,V,src,ok⟩ := yes
  exact ⟨q,a,b,c,F,V,sub F V src,ok⟩

theorem DerivedTests.include_cert
    {C D : Flex.Machine.Certificate P W n h N Q}
    {T : ∀ {F : Flex.Plans P W n h N Q}, Flex.Machine.Devices F → Prop}
    (sub : ∀ F V, C F V → D F V) (yes : DerivedTests.Admitted C unit T) :
    DerivedTests.Admitted D unit T := by
  obtain ⟨q,a,b,c,F,V,src,ok⟩ := yes
  exact ⟨q,a,b,c,F,V,sub F V src,ok⟩

variable {bits m q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

theorem OriginalTests.restrict
    {C D : Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    (tests : OriginalTests S len D unit e) (sub : ∀ F V, C F V → D F V) :
    OriginalTests S len C unit e where
  independent := tests.independent
  lengths := tests.lengths
  nike p ok := tests.nike p ⟨OriginalTests.include_cert sub ok.1,ok.2⟩
  se p ok := tests.se p ⟨OriginalTests.include_cert sub ok.1,ok.2⟩
  output p ok := tests.output p (OriginalTests.include_cert sub ok)

theorem DerivedTests.restrict
    {C D : Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h) Q}
    {enc : ∀ z, (P z).DK → Bits (bits z)}
    (tests : DerivedTests S len D unit enc) (sub : ∀ F V, C F V → D F V) :
    DerivedTests S len C unit enc where
  independent := tests.independent
  uniformKey := tests.uniformKey
  lengths := tests.lengths
  nike p ok := tests.nike p ⟨DerivedTests.include_cert sub ok.1,ok.2⟩
  se p ok := tests.se p ⟨DerivedTests.include_cert sub ok.1,ok.2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
