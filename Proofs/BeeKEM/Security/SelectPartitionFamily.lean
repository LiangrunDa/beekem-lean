module

public import Proofs.BeeKEM.Security.SelectPartitionBound
public import Proofs.BeeKEM.Security.RawFamily
public import Proofs.BeeKEM.Security.FlexFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Wave (Observers OutputSecure)
open scoped ENNReal

namespace RawGroups

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q L : Nat → Nat) :=
  ∀ z, Nat → Fin (Q z) → Fin (L z) → Raw.Cells (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Rates (Q L : Nat → Nat) :=
  ∀ z, Nat → Fin (Q z) → Fin (L z) → Nat → Bool → ℝ

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L : Nat → Nat}
    (D : Plans P W n h N Q L)

def left : NikePrograms P (Raw.Random P W n h N) := fun z k ↦ Raw.nike (grouped (D z k))
def right : SePrograms P (Raw.Random P W n h N) := fun z k ↦ Raw.se (grouped (D z k))

def terminal : Observers P n (Raw.PublicSide P W n h N) :=
  fun z k ↦ Raw.publicProgram (grouped (D z k))

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  ⟨⟨N, pn, fun z k _ ↦ Raw.nike_allows (grouped (D z k))⟩,
   ⟨N, pn, fun z k _ ↦ Raw.se_allows (grouped (D z k)) (len z) (fixed z)⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

structure Small : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  align : ∀ z k, 1 ≤ k → ∀ i r j b, (D z k i r j b).Aligned
  final : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testOut (grouped (D z k)) (S z))|)
  keys : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testH (grouped (D z k)) (S z))|)
  cipher : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Raw.testE (grouped (D z k)) (S z))|)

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
    (align : ∀ z k, 1 ≤ k → ∀ i r j b, (D z k i r j b).Aligned)
    (same : ∀ z k, 1 ≤ k → ∀ i r j b, (D z k i r j b).encode = e z)
    (hk : Averaging.Secure (Raw.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (Raw.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (out : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (S z) (n z) (h z) (N z) (Q z * L z * Q z)) fastO)
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) (allowedO : fastO (terminal D)) :
    Small D S := by
  obtain ⟨legalH, legalE⟩ := admissible D len pn fixed
  refine ⟨root, align, (out _ allowedO).mono ?_, hk _ ⟨allowedH, legalH⟩, enc _ ⟨allowedE, legalE⟩⟩
  intro z k pos
  have unif : ∀ l b, (grouped (D z k) l b).encode = e z :=
    fun _ _ ↦ same z k pos _ _ _ _
  rw [terminal, Raw.outputGame_eq _ (S z) unif]

variable {D S}

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h)
    (p : Rates Q L) (step : ∀ z k, 1 ≤ k → ∀ i r j b,
      p z k i r j.val b = (D z k i r j b).prob (S z) 0 ∧
      p z k i r (j.val+1) b = (D z k i r j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i r, diff (p z k i r (Q z)) = 0) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |∑ i, ∑ r, diff (p z k i r 0)|) := by
  have poly := (((PolyBound.const 2).mul (pq.mul pl)).mul pq).mul ph
  refine (((small.keys.add small.cipher).add small.final).mul_poly poly).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (grouped_bound (D z k) (S z) (p z k) (small.independent z) (small.align z k hk)
      (step z k hk) (last z k hk))).trans
  have cast : 2 * ((Q z * L z : Nat) : ℝ) * Q z * h z =
      ((2 * (Q z * L z) * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_add_le.trans
    (add_le_add ENNReal.ofReal_add_le le_rfl)) _

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {G : Family U Ω T R} {A : Family.Players U R}
    (small : Small D S) (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (obs : G.Observable A)
    (p : Rates Q L) (step : ∀ z k, 1 ≤ k → ∀ i r j b,
      p z k i r j.val b = (D z k i r j b).prob (S z) 0 ∧
      p z k i r (j.val+1) b = (D z k i r j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i r, diff (p z k i r (Q z)) = 0)
    (start : ∀ z k, 1 ≤ k → (G.game z).ki (G.law z) (A z) k = |∑ i, ∑ r, diff (p z k i r 0)|) :
    G.Indistinguishable A :=
  ⟨obs, (small.reduce pq pl ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end RawGroups

namespace FlexGroups

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q L : Nat → Nat) :=
  ∀ z, Nat → Fin (Q z) → Fin (L z) → Flex.Cells (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Rates (Q L : Nat → Nat) :=
  ∀ z, Nat → Fin (Q z) → Fin (L z) → Nat → Bool → ℝ

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L : Nat → Nat}
    (D : Plans P W n h N Q L)

def flatten : Flex.Plans P W n h N (fun z ↦ Q z * L z * Q z) :=
  fun z k ↦ grouped (D z k)

def left := Flex.left (flatten D)

def right := Flex.right (flatten D)

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  Flex.admissible (flatten D) len pn fixed

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

structure Small : Prop where
  base : Flex.Small (flatten D) S

variable {fastH : NikePrograms P (Flex.Random P W n h N) → Prop}
    {fastE : SePrograms P (Flex.Random P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat}

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (hk : Averaging.Secure (Flex.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (Flex.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) :
    Small D S :=
  ⟨Flex.of_secure (flatten D) S pn fixed root hk enc allowedH allowedE⟩

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

variable {D S}

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h)
    (p : Rates Q L) (step : ∀ z k, 1 ≤ k → ∀ i r j b,
      p z k i r j.val b = (D z k i r j b).prob (S z) 0 ∧
      p z k i r (j.val+1) b = (D z k i r j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i r, diff (p z k i r (Q z)) = 0) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |∑ i, ∑ r, diff (p z k i r 0)|) := by
  have poly := (((PolyBound.const 2).mul (pq.mul pl)).mul pq).mul ph
  refine ((small.base.keys.add small.base.cipher).mul_poly poly).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (grouped_derived_bound (D z k) (S z) (p z k) (small.base.independent z)
      (step z k hk) (last z k hk))).trans
  have cast : 2 * ((Q z * L z : Nat) : ℝ) * Q z * h z =
      ((2 * (Q z * L z) * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {G : Family U Ω T R} {A : Family.Players U R}
    (small : Small D S) (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (obs : G.Observable A)
    (p : Rates Q L) (step : ∀ z k, 1 ≤ k → ∀ i r j b,
      p z k i r j.val b = (D z k i r j b).prob (S z) 0 ∧
      p z k i r (j.val+1) b = (D z k i r j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i r, diff (p z k i r (Q z)) = 0)
    (start : ∀ z k, 1 ≤ k → (G.game z).ki (G.law z) (A z) k = |∑ i, ∑ r, diff (p z k i r 0)|) :
    G.Indistinguishable A :=
  ⟨obs, (small.reduce pq pl ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end FlexGroups

end Proofs.BeeKEM.Security.Live.Wide.Select
