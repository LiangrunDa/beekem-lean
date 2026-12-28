module

public import Proofs.BeeKEM.Security.OraclePaperDirectory
public import Proofs.BeeKEM.Security.PhaseCostPruneSampling

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Batch.Path (Sources)
open RandomBits
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits q : Nat → Nat} {ι : Type*}

structure Menu (P : Nat → Suite) where
  share : RandomBits.KeysClass P
  encrypt : RandomBits.CipherClass P

namespace Menu

variable (S : Setup P bits)

def original (F : ι → Atomic.Original.Entry P bits) : Menu P :=
  ⟨RandomBits.Original.sharedClass S.T F,RandomBits.Original.encryptionClass S.T F⟩

def tagged (F : ι → Atomic.Tagged.Entry P bits) : Menu P :=
  ⟨RandomBits.Tagged.sharedClass S.T F,RandomBits.Tagged.encryptionClass S.T F⟩

def tests (H : Menu P) :=
  RoundTrip.includeTest S.T S.e H.share

def registrations (q : Nat → Nat) (F : ι → Menu P) :=
  keys fun i ↦ keyImage S.T q (tests S (F i))

def encryptions (q : Nat → Nat) (F : ι → Menu P) :=
  ciphers fun i ↦ encImage S.T q (Atomic.length P bits) (F i).encrypt

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

structure Protocol (q : Nat → Nat) (H : Menu P) : Prop where
  hk : Unary.HKR S.S S.T q (tests S H)
  se : Unary.CPA S.S S.T q (Atomic.length P bits) H.encrypt

structure Public (q : Nat → Nat) (reveal : Bool) (F : ι → Menu P) : Prop where
  hk : HKR S.S reveal (registrations S q F)
  se : CPA S.S (Atomic.length P bits) (encryptions S q F)

variable {S} {reveal : Bool} {F : ι → Menu P}

theorem Public.of_allow {R : KeyClass P} {E : EncClass P}
    (hk : HKR S.S reveal R) (se : CPA S.S (Atomic.length P bits) E)
    (shared : ∀ n r v, registrations S q F n r v → R n r v)
    (encrypted : ∀ n r v, encryptions S q F n r v → E n r v) : Public S q reveal F :=
  ⟨fun n r v used ↦ hk n r v (shared n r v used),
   fun n r v used ↦ se n r v (encrypted n r v used)⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Public.item (ok : Public S q reveal F) (i : ι) : Protocol S q (F i) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨HKR.unary (HKR.keys_iff.mp ok.hk i) image_hk,
    CPA.unary (CPA.ciphers_iff.mp ok.se i) image_cpa⟩

theorem public_iff (pq : PolyBound q) (ok : S.Fast) :
    Public S q reveal F ↔ ∀ i, Protocol S q (F i) := by
  refine ⟨Public.item,fun h ↦ ?_⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨HKR.keys_iff.mpr fun i ↦ (key_iff pq (S.fast ok)).mpr (h i).hk,
    CPA.ciphers_iff.mpr fun i ↦ (enc_iff pq (S.fast ok)).mpr (h i).se⟩

end Menu

end Proofs.BeeKEM.Security.Oracle.Paper
