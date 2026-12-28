module

public import Proofs.BeeKEM.Security.OracleRandomBitsOriginalBound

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

namespace Original

variable (T : Primitive P) (cert : Atomic.Original.Certificate P bits m q h Q) (u : Nat → Nat)

def keys : KeysClass P := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.OneTimed V u ∧
    c = shared T V

def ciphers : CipherClass P := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.SingleTimed V u ∧
    c = encrypted T V

def outputs : OutputClass P bits := fun c ↦
  Compile.OriginalTests.Admitted cert u fun V ↦
    Compile.Original.OutputTimed V u ∧
    c = exposed T V

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {T cert u} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}

theorem tests (ready : T.Fast) (pb : PolyBound bits) (pm : PolyBound m)
    (pq : PolyBound q) (law : T.Law S)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (hk : HKR S (keys T cert u)) (se : CPA S len (ciphers T cert u))
    (out : Root S e (outputs T cert u)) :
    Compile.OriginalTests S len cert u e := by
  refine ⟨independent,lengths,?_,?_,?_⟩
  · rintro _ ⟨⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩,_⟩
    refine Secure.bound hk (a := shared T V) ⟨short,ph,pn,pu,D,V,fromV,timed,rfl⟩
      (shared_fast ready pb pm pq ph short timed) ?_
    exact fun z k _ ↦ key_bound V law independent len z k
  · rintro _ ⟨⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩,_⟩
    refine Secure.bound se (a := encrypted T V) ⟨short,ph,pn,pu,D,V,fromV,timed,rfl⟩
      (encrypted_fast ready pb pm pq ph short timed len lengths) ?_
    exact fun z k _ ↦ cipher_bound V law independent len z k
  · rintro _ ⟨short,ph,pn,pu,D,V,fromV,rfl,timed⟩
    refine Secure.bound out (a := exposed T V) ⟨short,ph,pn,pu,D,V,fromV,timed,rfl⟩
      (exposed_fast ready pb pm pq ph short timed) ?_
    exact fun z k _ ↦ output_bound V law independent e z k

end Original

end Proofs.BeeKEM.Security.Oracle.RandomBits
