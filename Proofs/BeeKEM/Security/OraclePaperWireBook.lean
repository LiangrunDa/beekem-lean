module

public import Proofs.BeeKEM.Security.OraclePaperWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open RandomBits.Unary (Tests Efficient)

namespace Wire

variable {P : Nat → Suite} {bits q : Nat → Nat} {S : Setup P bits}
    {ι : Type*} (B : Wire S)

def registeredTests (q : Nat → Nat) (F : ι → Menu P) : KeyClass B.family :=
  fun n r v ↦ n = (fun _ ↦ 2) ∧ r = (fun _ ↦ 1) ∧
    ∃ i p, RandomBits.Unary.shared S.T q (F i).share p ∧ HEq v (B.shared p)

def cipherTests (q : Nat → Nat) (F : ι → Menu P) : EncClass B.family :=
  fun n r v ↦ n = (fun _ ↦ 1) ∧ r = (fun _ ↦ 1) ∧
    ∃ i p, RandomBits.Unary.encrypted S.T q (Atomic.length P bits) (F i).encrypt p ∧ HEq v (B.cipher p)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).SK]

structure Secure (q : Nat → Nat) (reveal : Bool) (F : ι → Menu P) : Prop where
  hk : HKR B.source reveal (B.registeredTests q F)
  se : CPA B.source (Atomic.length B.family bits) (B.cipherTests q F)

variable {B} {reveal : Bool} {F : ι → Menu P}

theorem Secure.of_allow {R : KeyClass B.family} {E : EncClass B.family}
    (hk : HKR B.source reveal R) (se : CPA B.source (Atomic.length B.family bits) E)
    (shared : ∀ n r v, B.registeredTests q F n r v → R n r v)
    (encrypted : ∀ n r v, B.cipherTests q F n r v → E n r v) : B.Secure q reveal F :=
  ⟨fun n r v used ↦ hk n r v (shared n r v used),
   fun n r v used ↦ se n r v (encrypted n r v used)⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Secure.item (secure : B.Secure q reveal F) (ok : S.Fast) (cheap : B.Fast) (i : ι) :
    RandomBits.Unary.HKR S.S S.T q (F i).share ∧
      RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits) (F i).encrypt := by
  constructor
  · intro a used fast
    exact double_small (B.shared_adv a)
      (secure.hk _ _ _ ⟨rfl,rfl,i,a,used,HEq.rfl⟩ (PolyBound.const 2) (PolyBound.const 1)
        (B.shared_fast reveal ok fast))
  · intro a used fast
    exact double_small (B.cipher_adv a)
      (secure.se _ _ _ ⟨rfl,rfl,i,a,used,HEq.rfl⟩ (PolyBound.const 1) (PolyBound.const 1)
        (B.cipher_fast cheap fast))

theorem Secure.core (secure : B.Secure q reveal F) (ok : S.Fast)
    (pq : PolyBound q) (cheap : B.Fast) : Menu.Core S q reveal F := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨HKR.keys_iff.mpr fun i ↦
      (key_iff pq (S.fast ok)).mpr (secure.item ok cheap i).1,
    CPA.ciphers_iff.mpr fun i ↦
      (enc_iff pq (S.fast ok)).mpr (secure.item ok cheap i).2⟩

theorem core_iff (ok : S.Fast) (pq : PolyBound q) (cheap : B.Fast) :
    B.Secure q reveal F ↔ Menu.Core S q reveal F := by
  refine ⟨fun sec ↦ sec.core ok pq cheap,fun core ↦ ?_⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have tape := S.fast ok
  constructor
  · rintro n r v ⟨rfl,rfl,i,a,used,eq⟩ _ _ _
    obtain rfl := eq_of_heq eq
    have act : Efficient (fun _ ↦ keyCost) a := by
      obtain ⟨v,_,price,rfl⟩ := used
      exact RandomBits.Unary.efficient ((tape.pairs.both tape.pairs).both tape.keys)
        (RandomBits.Unary.rangePos q) (pq.add (PolyBound.const 2)) (PolyBound.const 12) price
    exact half_small (B.shared_adv a) (HKR.unary (HKR.keys_iff.mp core.hk i) image_hk a used act)
  · rintro n r v ⟨rfl,rfl,i,a,used,eq⟩ _ _ _
    obtain rfl := eq_of_heq eq
    have act : Efficient (fun z ↦ cipherCost (Atomic.length P bits z)) a := by
      obtain ⟨v,_,price,rfl⟩ := used
      exact RandomBits.Unary.efficient (tape.keys.both tape.coins)
        (RandomBits.Unary.rangePos q) (pq.add (PolyBound.const 2)) (PolyBound.const 12) price
    exact half_small (B.cipher_adv a)
      (CPA.unary (CPA.ciphers_iff.mp core.se i) image_cpa a used act)

def audited (S : Setup P bits) (F : ι → Menu P) (i : ι) : Menu P :=
  ⟨Menu.tests S (F i),(F i).encrypt⟩

theorem audited_iff (ok : S.Fast) (pq : PolyBound q) (cheap : B.Fast) :
    B.Secure q reveal (audited S F) ↔ Menu.Public S q reveal F := by
  rw [core_iff ok pq cheap]
  exact ⟨fun h ↦ ⟨h.hk,h.se⟩,fun h ↦ ⟨h.hk,h.se⟩⟩

theorem perfect_iff (ok : S.Fast) (pq : PolyBound q) (cheap : B.Fast)
    (perfect : ∀ z x, S.failure z x = false) :
    B.Secure q reveal F ↔ Menu.Public S q reveal F :=
  (core_iff ok pq cheap).trans (Menu.perfect_iff pq ok perfect).symm

end Wire

end Proofs.BeeKEM.Security.Oracle.Paper
