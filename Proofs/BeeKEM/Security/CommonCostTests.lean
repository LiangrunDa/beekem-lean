module

public import Proofs.BeeKEM.Security.CommonCostEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory IdealSecret Batch.Path
open Lottery (Short)
open _root_.Proofs.BeeKEM.Security.Wave (Observers)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q p unit : Nat → Nat}

namespace OriginalTests

open Original (Devices Certificate OneTimed SingleTimed OutputTimed Bounded timed)

variable (cert : Certificate P W n h N Q) (unit : Nat → Nat)

def Admitted (T : ∀ {D : Direct.Plans P W n h N Q}, Devices D → Prop) : Prop :=
  Short Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D, ∃ V : Devices D, cert D V ∧ T V

def Key (a : Oracle.OneKey.Programs P (Raw.Random P W n h N)) :=
  Admitted cert unit fun {D} V ↦ a = Oracle.OneKey.programs (Direct.left D) N ∧ OneTimed V unit

def Cipher (a : Oracle.Single.Programs P (Raw.Random P W n h N)) :=
  Admitted cert unit fun {D} V ↦ a = Oracle.Single.programs (Direct.right D) N ∧ SingleTimed V unit

def Output (a : Observers P n (Raw.PublicSide P W n h N)) :=
  Admitted cert unit fun {D} V ↦ a = Direct.terminal D ∧ OutputTimed V unit

variable {cert unit} {D : Direct.Plans P W n h N Q} {V : Devices D}

theorem permits (pq : Short Q) (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p)
    (pu : PolyBound unit) (source : cert D V) (price : Bounded V p) :
    Key cert unit (Oracle.OneKey.programs (Direct.left D) N) ∧
    Cipher cert unit (Oracle.Single.programs (Direct.right D) N) ∧
    Output cert unit (Direct.terminal D) := by
  obtain ⟨l,r,o⟩ := timed ph pn pp pu price
  exact ⟨⟨pq,ph,pn,pu,D,V,source,rfl,l⟩, ⟨pq,ph,pn,pu,D,V,source,rfl,r⟩,
    ⟨pq,ph,pn,pu,D,V,source,rfl,o⟩⟩

end OriginalTests

namespace DerivedTests

open Flex.Machine (Devices Certificate Bounded)
open TaggedCost (OneTimed SingleTimed timed)

variable (cert : Certificate P W n h N Q) (unit : Nat → Nat)

def Admitted (T : ∀ {D : Flex.Plans P W n h N Q}, Devices D → Prop) : Prop :=
  Short Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D, ∃ V : Devices D, cert D V ∧ T V

def Key (a : Oracle.OneKey.Programs P (Flex.Random P W n h N)) :=
  Admitted cert unit fun {D} V ↦
    a = Oracle.OneKey.programs (Flex.left D) (fun z ↦ N z+1) ∧ OneTimed V unit

def Cipher (a : Oracle.Single.Programs P (Flex.Random P W n h N)) :=
  Admitted cert unit fun {D} V ↦ a = Oracle.Single.programs (Flex.right D) N ∧ SingleTimed V unit

variable {cert unit} {D : Flex.Plans P W n h N Q} {V : Devices D}

theorem permits (pq : Short Q) (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p)
    (pu : PolyBound unit) (source : cert D V) (price : Bounded V p) :
    Key cert unit (Oracle.OneKey.programs (Flex.left D) (fun z ↦ N z+1)) ∧
    Cipher cert unit (Oracle.Single.programs (Flex.right D) N) := by
  obtain ⟨l,r⟩ := timed ph pn pp pu price
  exact ⟨⟨pq,ph,pn,pu,D,V,source,rfl,l⟩, ⟨pq,ph,pn,pu,D,V,source,rfl,r⟩⟩

end DerivedTests

variable {bits m q : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat)

structure OriginalTests (cert : Original.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) Q) (unit : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ OriginalTests.Key cert unit a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ OriginalTests.Cipher cert unit a ∧ Oracle.Single.Allowed len a)
  output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
    (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
      (Q z)) (OriginalTests.Output cert unit)

structure DerivedTests (cert : Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h
    (sizes m q h) Q) (unit : Nat → Nat) (enc : ∀ z, (P z).DK → Bits (bits z)) : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z))
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure
    (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ DerivedTests.Key cert unit a ∧ Oracle.OneKey.Allowed a)
  se : Averaging.Secure
    (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
    (fun a ↦ DerivedTests.Cipher cert unit a ∧ Oracle.Single.Allowed len a)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
