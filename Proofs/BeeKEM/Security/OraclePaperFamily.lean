module

public import Proofs.BeeKEM.Security.OraclePaperAgreement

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

variable {P : Nat → Suite} {q : Nat → Nat}

abbrev KeyClass (P : Nat → Suite) :=
  ∀ n r : Nat → Nat, Tests (fun z ↦ HK (P z) (n z) (r z)) → Prop

abbrev EncClass (P : Nat → Suite) :=
  ∀ n r : Nat → Nat, Tests (fun z ↦ IND (P z) (n z) (r z)) → Prop

def AdmitsHK (allowed : KeyClass P) (T : Primitive P) (q : Nat → Nat)
    (H : RandomBits.KeysClass P) : Prop :=
  ∀ a, Unary.shared T q H a → allowed (fun _ ↦ 2) (fun _ ↦ 1) (fun z ↦ enroll (a z))

def AdmitsIND (allowed : EncClass P) (T : Primitive P) (q : Nat → Nat)
    (len : ∀ z, (P z).SK → Nat) (C : RandomBits.CipherClass P) : Prop :=
  ∀ a, Unary.encrypted T q len C a →
    allowed (fun _ ↦ 1) (fun _ ↦ 1) (fun z ↦ encrypt (a z))

theorem efficient_hk (reveal : Bool) {a : Tests (fun z ↦ Key (P z))}
    (fast : Efficient (fun _ ↦ keyCost) a) :
    Efficient (fun _ ↦ price (registered reveal)) (fun z ↦ enroll (a z)) := by
  obtain ⟨b,pb,cheap⟩ := fast
  exact ⟨_,pb.add (PolyBound.const 4),fun z ↦ enroll_within reveal (cheap z)⟩

theorem efficient_cpa {len : ∀ z, (P z).SK → Nat} {a : Tests (fun z ↦ Cipher (P z))}
    (fast : Efficient (fun z ↦ cipherCost (len z)) a) :
    Efficient (fun z ↦ price (admissible (len z))) (fun z ↦ encrypt (a z)) := by
  obtain ⟨b,pb,cheap⟩ := fast
  exact ⟨_,pb.add (PolyBound.const 1),fun z ↦ encrypt_within _ (cheap z)⟩

theorem double_small {a b : Nat → ℝ} (same : ∀ z, 2 * a z = b z)
    (small : Negligible (fun z ↦ ENNReal.ofReal (a z))) :
    Negligible (fun z ↦ ENNReal.ofReal (b z)) := by
  refine (small.add small).mono fun z ↦ ?_
  rw [← same z,two_mul]
  exact ENNReal.ofReal_add_le

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def HKR (S : ∀ z, Sources (P z) Unit) (reveal : Bool) (allowed : KeyClass P) : Prop :=
  ∀ n r v, allowed n r v → PolyBound n → PolyBound r →
    Efficient (fun _ ↦ price (registered reveal)) v →
    Negligible (fun z ↦ ENNReal.ofReal (advantage (v z) hkAnswer
      (kgLaw (S z).pairs (S z).keys (n z) (r z))))

def CPA (S : ∀ z, Sources (P z) Unit) (len : ∀ z, (P z).SK → Nat) (allowed : EncClass P) :
    Prop :=
  ∀ n r v, allowed n r v → PolyBound n → PolyBound r →
    Efficient (fun z ↦ price (admissible (len z))) v →
    Negligible (fun z ↦ ENNReal.ofReal (advantage (v z) cpaAnswer
      (encLaw (P := P z) (S z).keys (S z).coins (n z) (r z))))

variable {T : Primitive P} {S : ∀ z, Sources (P z) Unit}
    [∀ z, Countable (P z).DK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem HKR.unary [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    {allow : KeyClass P} {reveal : Bool} {H : RandomBits.KeysClass P}
    (secure : HKR S reveal allow) (admit : AdmitsHK allow T q H) :
    Unary.HKR S T q H := by
  intro a used fast
  have tiny := secure _ _ _ (admit a used) (PolyBound.const 2) (PolyBound.const 1)
    (efficient_hk reveal fast)
  refine double_small (fun z ↦ ?_) tiny
  refine Eq.trans ?_ (hk_gap (S z).pairs (S z).keys (a z))
  exact twice _ _ _ (Set.to_countable _).measurableSet

theorem CPA.unary [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins]
    {allow : EncClass P} {len : ∀ z, (P z).SK → Nat} {C : RandomBits.CipherClass P}
    (secure : CPA S len allow) (admit : AdmitsIND allow T q len C) :
    Unary.CPA S T q len C := by
  intro a used fast
  have tiny := secure _ _ _ (admit a used) (PolyBound.const 1) (PolyBound.const 1)
    (efficient_cpa fast)
  refine double_small (fun z ↦ ?_) tiny
  refine Eq.trans ?_ (cpa_gap (S z).keys (S z).coins (a z))
  exact twice _ _ _ (Set.to_countable _).measurableSet

end Proofs.BeeKEM.Security.Oracle.Paper
