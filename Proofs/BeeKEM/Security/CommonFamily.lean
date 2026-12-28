module

public import Proofs.BeeKEM.Security.CommonFinite
public import Proofs.BeeKEM.Security.OracleOneKeySelect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Wave (Observers OutputSecure)
open scoped ENNReal

namespace Direct

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ z, Nat → Raw.Cells (P z) (W z) (n z) (h z) (N z) (Q z)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Plans P W n h N Q)

def left : NikePrograms P (Raw.Random P W n h N) := fun z k ↦ Raw.nike (D z k)
def right : SePrograms P (Raw.Random P W n h N) := fun z k ↦ Raw.se (D z k)

def terminal : Observers P n (Raw.PublicSide P W n h N) :=
  fun z k ↦ Raw.publicProgram (D z k)

theorem oneKey_fit : Oracle.OneKey.Fits (left D) N :=
  fun z k _ ↦ Raw.nike_allows (D z k)

theorem single_fit : Oracle.Single.Fits (right D) N :=
  fun z k _ ↦ Raw.allows (ok := fun a ↦ a.count ≤ N z)
    (D z k) Raw.Delivery.se (fun _ _ ↦ le_rfl)

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  ⟨⟨N, pn, fun z k _ ↦ Raw.nike_allows (D z k)⟩,
   ⟨N, pn, fun z k _ ↦ Raw.se_allows (D z k) (len z) (fixed z)⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

structure Small : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  align : ∀ z k, 1 ≤ k → ∀ j b, (D z k j b).Aligned
  final : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testOut (D z k) (S z))|)
  keys : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testH (D z k) (S z))|)
  cipher : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testE (D z k) (S z))|)

variable {fastH : NikePrograms P (Raw.Random P W n h N) → Prop}
    {fastE : SePrograms P (Raw.Random P W n h N) → Prop}
    {fastO : Observers P n (Raw.PublicSide P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat} {e : ∀ z, (P z).SK ↪ Bits (n z)}

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (align : ∀ z k, 1 ≤ k → ∀ j b, (D z k j b).Aligned)
    (same : ∀ z k, 1 ≤ k → ∀ j b, (D z k j b).encode = e z)
    (hk : Averaging.Secure (Raw.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (Raw.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (out : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (S z) (n z) (h z) (N z) (Q z)) fastO)
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) (allowedO : fastO (terminal D)) :
    Small D S := by
  obtain ⟨legalH, legalE⟩ := admissible D len pn fixed
  refine ⟨root, align, (out _ allowedO).mono ?_, hk _ ⟨allowedH, legalH⟩, enc _ ⟨allowedE, legalE⟩⟩
  intro z k pos
  have unif : ∀ l b, (D z k l b).encode = e z :=
    fun _ _ ↦ same z k pos _ _
  rw [terminal, Raw.outputGame_eq _ (S z) unif]

end Direct

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}

theorem flex_oneKey_fit (D : Flex.Plans P W n h N Q) :
    Oracle.OneKey.Fits (Flex.left D) (fun z ↦ N z + 1) :=
  fun z k _ ↦ Flex.nike_allows (D z k)

theorem flex_single_fit (D : Flex.Plans P W n h N Q) :
    Oracle.Single.Fits (Flex.right D) N :=
  fun z k _ ↦ Flex.allows (ok := fun a ↦ a.count ≤ N z)
    (D z k) Flex.Delivery.se (fun _ _ ↦ le_rfl)

abbrev Series (m q L M : Nat → Nat) := ∀ z k, Design (m z) (q z) k (L z) (M z)

variable {m q L M bits : Nat → Nat}

def rawPlans (J : Series m q L M) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z)) :
    Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine (rawSet (J z k) (hh z) (e z) (fill z) (A z) (pad z))

def flexPlans (J : Series m q L M) (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Derived.Actors P bits m q) (pad : ∀ z, Bits (bits z)) :
    Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun z k ↦ AllowedTargets.combine (flexSet (J z k) (hh z) (enc z) (fill z) (A z) (pad z))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
