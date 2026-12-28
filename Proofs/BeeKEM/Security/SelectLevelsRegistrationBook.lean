module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationWidth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle Oracle.Paper
open Oracle.RandomBits.Unary (Tests Efficient)

variable {fee : Nat → Nat} {reveal : Bool} {R : KeyClass P}

def program (enc : ∀ z, (P z).DK → Bits (bits z)) (fee : Nat → Nat) :
    Tests fun z ↦ HK (P z) 3 2 :=
  fun z ↦ test (P := P z) (first ∘ enc z) (fee z)

def addTest (enc : ∀ z, (P z).DK → Bits (bits z)) (fee : Nat → Nat)
    (R : KeyClass P) : KeyClass P :=
  fun n r v ↦ R n r v ∨ (n = (fun _ ↦ 3) ∧ r = (fun _ ↦ 2) ∧ HEq v (program enc fee))

variable (enc : ∀ z, (P z).DK → Bits (bits z))

theorem efficient (cheap : PolyBound fee) :
    Efficient (fun _ ↦ price (registered reveal)) (program enc fee) :=
  ⟨_,(cheap.add cheap).add (PolyBound.const 10),fun z ↦ within (P := P z) (first ∘ enc z) (fee z) reveal⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (U : ∀ z, Sources (P z) Unit)
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, Countable (P z).DK] [∀ z, MeasurableSingletonClass (P z).DK]
    (law : ∀ z, MeasurePreserving (enc z) (U z).keys (uniform (bits z)))
include law

theorem rate_iff (fee : Nat → Nat) :
    Negligible (fun z ↦ ENNReal.ofReal (Paper.advantage (program enc fee z) hkAnswer
      (kgLaw (U z).pairs (U z).keys 3 2))) ↔
    Negligible (fun z ↦ active (bits z) (Groups.coincidence (U z))) := by
  constructor
  · intro tiny
    refine (tiny.mul_poly (PolyBound.const 4)).mono fun z ↦ ?_
    rw [Nat.cast_ofNat]
    exact (exact_mass _ _ (fee z) (law z)).ge
  intro tiny
  refine tiny.mono fun z ↦ ?_
  rw [← exact_mass _ _ (fee z) (law z)]
  exact le_mul_of_one_le_left' (by norm_num)

theorem added_iff (cheap : PolyBound fee) :
    HKR U reveal (addTest enc fee R) ↔ HKR U reveal R ∧
      Negligible (fun z ↦ active (bits z) (Groups.coincidence (U z))) := by
  constructor
  · intro yes
    refine ⟨fun n r v h ↦ yes n r v (.inl h),(rate_iff enc U law fee).mp ?_⟩
    exact yes _ _ _ (.inr ⟨rfl,rfl,HEq.rfl⟩) (PolyBound.const 3) (PolyBound.const 2)
      (efficient enc cheap)
  rintro ⟨base,tiny⟩ n r v (used|⟨rfl,rfl,same⟩) hn hr ok
  · exact base n r v used hn hr ok
  obtain rfl := eq_of_heq same
  exact (rate_iff enc U law fee).mpr tiny

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration
