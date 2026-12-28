module

public import Proofs.BeeKEM.Security.OraclePaperBook
public import Proofs.BeeKEM.Security.OraclePaperCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Menu

variable {P : Nat → Suite} {bits q : Nat → Nat} {ι : Type*}
    (S : Setup P bits)

def primary (q : Nat → Nat) (F : ι → Menu P) :=
  keys fun i ↦ keyImage S.T q (F i).share

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

structure Core (q : Nat → Nat) (reveal : Bool) (F : ι → Menu P) : Prop where
  hk : HKR S.S reveal (primary S q F)
  se : CPA S.S (Atomic.length P bits) (encryptions S q F)

variable {S} {reveal : Bool} {F : ι → Menu P}

theorem Core.of_allow {R : KeyClass P} {E : EncClass P}
    (hk : HKR S.S reveal R) (se : CPA S.S (Atomic.length P bits) E)
    (shared : ∀ n r v, primary S q F n r v → R n r v)
    (encrypted : ∀ n r v, encryptions S q F n r v → E n r v) : Core S q reveal F :=
  ⟨fun n r v used ↦ hk n r v (shared n r v used),
   fun n r v used ↦ se n r v (encrypted n r v used)⟩

theorem Public.core (pub : Public S q reveal F) : Core S q reveal F := by
  refine ⟨?_,pub.se⟩
  rintro n r v ⟨i,hn,hr,a,⟨w,allowed,fast,eq⟩,same⟩
  exact pub.hk n r v ⟨i,hn,hr,a,⟨w,Or.inr allowed,fast,eq⟩,same⟩

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (pq : PolyBound q) (ok : S.Fast)

include pq ok

theorem Core.with_check (core : Core S q reveal F)
    (correct : Negligible S.error) (honest : Negligible S.honestError) :
    Public S q reveal F := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨HKR.keys_iff.mpr fun i ↦ ?_,core.se⟩
  apply (key_iff pq (S.fast ok)).mpr
  exact (S.checked_iff ok pq correct _).mpr
    ⟨HKR.unary (HKR.keys_iff.mp core.hk i) image_hk,honest⟩

theorem core_iff [Nonempty ι] (correct : Negligible S.error) :
    Public S q reveal F ↔ Core S q reveal F ∧ Negligible S.honestError := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun pub ↦ ⟨pub.core,S.from_hkr ok pq (pub.item i).hk correct⟩,
    fun h ↦ h.1.with_check pq ok correct h.2⟩

theorem perfect_iff (perfect : ∀ z x, S.failure z x = false) :
    Public S q reveal F ↔ Core S q reveal F :=
  ⟨Public.core,
    fun h ↦ h.with_check pq ok (S.perfect perfect) (S.exact (S.honest_perfect perfect))⟩

end Menu

end Proofs.BeeKEM.Security.Oracle.Paper
