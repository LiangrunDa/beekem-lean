module

public import Proofs.BeeKEM.Security.OraclePaperFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Batch.Path (Sources)
open RandomBits
open RandomBits.Unary (Tests Efficient)
open Live.Phase.Learning.Meter (Primitive)

variable {P : Nat → Suite} {q : Nat → Nat} {ι : Type*}

def keyImage (T : Primitive P) (q : Nat → Nat) (H : RandomBits.KeysClass P) : KeyClass P :=
  fun n r v ↦ n = (fun _ ↦ 2) ∧ r = (fun _ ↦ 1) ∧
    ∃ a, Unary.shared T q H a ∧ HEq v (fun z ↦ enroll (a z))

def encImage (T : Primitive P) (q : Nat → Nat) (len : ∀ z, (P z).SK → Nat)
    (C : RandomBits.CipherClass P) : EncClass P :=
  fun n r v ↦ n = (fun _ ↦ 1) ∧ r = (fun _ ↦ 1) ∧
    ∃ a, Unary.encrypted T q len C a ∧ HEq v (fun z ↦ encrypt (a z))

def keys (H : ι → KeyClass P) : KeyClass P := fun n r v ↦ ∃ i, H i n r v

def ciphers (C : ι → EncClass P) : EncClass P := fun n r v ↦ ∃ i, C i n r v

variable {T : Primitive P} {len : ∀ z, (P z).SK → Nat} {reveal : Bool}
    {H : RandomBits.KeysClass P} {C : RandomBits.CipherClass P}

theorem image_hk : AdmitsHK (keyImage T q H) T q H :=
  fun a ha ↦ ⟨rfl,rfl,a,ha,HEq.rfl⟩

theorem image_cpa : AdmitsIND (encImage T q len C) T q len C :=
  fun a ha ↦ ⟨rfl,rfl,a,ha,HEq.rfl⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem HKR.keys_iff {F : ι → KeyClass P} :
    HKR S reveal (keys F) ↔ ∀ i, HKR S reveal (F i) := by
  constructor
  · exact fun sec i n r v item ↦ sec n r v ⟨i,item⟩
  · rintro sec n r v ⟨i,item⟩
    exact sec i n r v item

theorem CPA.ciphers_iff {F : ι → EncClass P} :
    CPA S len (ciphers F) ↔ ∀ i, CPA S len (F i) := by
  constructor
  · exact fun sec i n r v item ↦ sec n r v ⟨i,item⟩
  · rintro sec n r v ⟨i,item⟩
    exact sec i n r v item

theorem half_small {a b : Nat → ℝ} (same : ∀ z, 2 * a z = b z)
    (small : Negligible (fun z ↦ ENNReal.ofReal (b z))) :
    Negligible (fun z ↦ ENNReal.ofReal (a z)) := by
  refine small.mono fun z ↦ ?_
  rw [← same z,two_mul]
  rcases le_total (a z) 0 with left | right
  · rw [ENNReal.ofReal_of_nonpos left]
    exact zero_le
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right right)

variable [∀ z, Countable (P z).DK] [∀ z, MeasurableSingletonClass (P z).DK]
    (pq : PolyBound q) (tape : T.Fast)

include pq tape

theorem key_iff [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK] :
    HKR S reveal (keyImage T q H) ↔ Unary.HKR S T q H := by
  refine ⟨fun sec ↦ HKR.unary sec image_hk,?_⟩
  rintro sec n r v ⟨rfl,rfl,a,used,eq⟩ _ _ _
  obtain rfl := eq_of_heq eq
  have act : Efficient (fun _ ↦ keyCost) a := by
    obtain ⟨v,_,price,rfl⟩ := used
    exact Unary.efficient ((tape.pairs.both tape.pairs).both tape.keys)
      (Unary.rangePos q) (pq.add (PolyBound.const 2)) (PolyBound.const 12) price
  refine half_small (fun z ↦ ?_) (sec a used act)
  refine Eq.trans ?_ (hk_gap (S z).pairs (S z).keys (a z))
  exact twice _ _ _ (Set.to_countable _).measurableSet

theorem enc_iff [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] :
    CPA S len (encImage T q len C) ↔ Unary.CPA S T q len C := by
  refine ⟨fun sec ↦ CPA.unary sec image_cpa,?_⟩
  rintro sec n r v ⟨rfl,rfl,a,used,eq⟩ _ _ _
  obtain rfl := eq_of_heq eq
  have act : Efficient (fun z ↦ cipherCost (len z)) a := by
    obtain ⟨v,_,price,rfl⟩ := used
    exact Unary.efficient (tape.keys.both tape.coins)
      (Unary.rangePos q) (pq.add (PolyBound.const 2)) (PolyBound.const 12) price
  refine half_small (fun z ↦ ?_) (sec a used act)
  refine Eq.trans ?_ (cpa_gap (S z).keys (S z).coins (a z))
  exact twice _ _ _ (Set.to_countable _).measurableSet

end Proofs.BeeKEM.Security.Oracle.Paper
