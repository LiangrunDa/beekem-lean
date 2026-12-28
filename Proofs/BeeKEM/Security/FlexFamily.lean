module

public import Proofs.BeeKEM.Security.FlexBound
public import Proofs.BeeKEM.Security.Composition

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open MeasureTheory Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ z, Nat → Cells (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Random (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  fun z ↦ Private (P z) (W z) (n z) (h z) (N z)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Plans P W n h N Q)

def left : NikePrograms P (Random P W n h N) := fun z k ↦ nike (D z k)
def right : SePrograms P (Random P W n h N) := fun z k ↦ se (D z k)

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  ⟨⟨fun z ↦ N z+1, pn.add (PolyBound.const 1), fun z k _ ↦ nike_allows (D z k)⟩,
   ⟨N, pn, fun z k _ ↦ se_allows (D z k) (len z) (fixed z)⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

noncomputable def batch (n h N : Nat → Nat) (len : ∀ z, (P z).SK → Nat) :
    Batch.Sources P (Random P W n h N) where
  seed z := own (S z) (n z) (h z) (N z)
  pairs z := (S z).pairs
  symmetric z := (S z).keys
  encryption z := (S z).coins
  length := len
  seed_prob _ := inferInstance
  pairs_prob _ := inferInstance
  sym_prob _ := inferInstance
  enc_prob _ := inferInstance

structure Small : Prop where
  independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs
  keys : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testH (D z k) (S z))|)
  cipher : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testE (D z k) (S z))|)

variable {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat}

theorem left_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (left D z k).gap ((batch S n h N len).nikeGame z) = |diff (testH (D z k) (S z))| := rfl

theorem right_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (right D z k).gap ((batch S n h N len).encryptionGame z) = |diff (testE (D z k) (S z))| := rfl

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (hk : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) :
    Small D S := by
  obtain ⟨legalH, legalE⟩ := admissible D len pn fixed
  exact ⟨root, hk _ ⟨allowedH, legalH⟩, enc _ ⟨allowedE, legalE⟩⟩

variable {D S} [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

abbrev Rates := Nat → Nat → Nat → Bool → ℝ

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h)
    (p : Rates) (step : ∀ z k, 1 ≤ k → ∀ j b,
      p z k j.val b = (D z k j b).prob (S z) 0 ∧
      p z k (j.val+1) b = (D z k j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → diff (p z k (Q z)) = 0) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |diff (p z k 0)|) := by
  have poly := ((PolyBound.const 2).mul pq).mul ph
  refine ((small.keys.add small.cipher).mul_poly poly).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (bound (D z k) (S z) (p z k) (small.independent z) (step z k hk) (last z k hk))).trans
  have cast : 2 * (Q z : ℝ) * h z = ((2 * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {G : Family U Ω T R} {A : Family.Players U R}
    (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h) (obs : G.Observable A)
    (p : Rates) (step : ∀ z k, 1 ≤ k → ∀ j b,
      p z k j.val b = (D z k j b).prob (S z) 0 ∧
      p z k (j.val+1) b = (D z k j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → diff (p z k (Q z)) = 0)
    (start : ∀ z k, 1 ≤ k → (G.game z).ki (G.law z) (A z) k = |diff (p z k 0)|) :
    G.Indistinguishable A :=
  ⟨obs, (small.reduce pq ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end Proofs.BeeKEM.Security.Flex
