module

public import Proofs.BeeKEM.Security.FlexTwin

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Twin

open MeasureTheory Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ z, Nat → Grid (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Rates (Q : Nat → Nat) := ∀ z, Nat → Fin (Q z) → Nat → Bool → ℝ

abbrev count (Q : Nat → Nat) := fun z ↦ Q z * Q z

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Plans P W n h N Q)

def flatten : Flex.Plans P W n h N (count Q) := fun z k ↦ twin (D z k)

def left := Flex.left (flatten D)
def right := Flex.right (flatten D)

theorem count_poly (pq : PolyBound Q) : PolyBound (count Q) := pq.mul pq

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  Flex.admissible (flatten D) len pn fixed

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

structure Small : Prop where
  base : Flex.Small (flatten D) S

variable {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat}

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (hk : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) :
    Small D S :=
  ⟨Flex.of_secure (flatten D) S pn fixed root hk enc allowedH allowedE⟩

variable {D S} [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h)
    (p : Rates Q) (step : ∀ z k, 1 ≤ k → ∀ i j b,
      p z k i j.val b = (D z k i j b).prob (S z) 0 ∧
      p z k i (j.val+1) b = (D z k i j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i, diff (p z k i (Q z)) = 0) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |∑ i, diff (p z k i 0)|) := by
  have poly := (((PolyBound.const 2).mul pq).mul pq).mul ph
  refine ((small.base.keys.add small.base.cipher).mul_poly poly).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (twin_bound (D z k) (S z) (p z k) (small.base.independent z)
      (step z k hk) (last z k hk))).trans
  have cast : 2 * (Q z : ℝ) * Q z * h z = ((2 * Q z * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {G : Family U Ω T R} {A : Family.Players U R}
    (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h) (obs : G.Observable A)
    (p : Rates Q) (step : ∀ z k, 1 ≤ k → ∀ i j b,
      p z k i j.val b = (D z k i j b).prob (S z) 0 ∧
      p z k i (j.val+1) b = (D z k i j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i, diff (p z k i (Q z)) = 0)
    (start : ∀ z k, 1 ≤ k → (G.game z).ki (G.law z) (A z) k = |∑ i, diff (p z k i 0)|) :
    G.Indistinguishable A :=
  ⟨obs, (small.reduce pq ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end Proofs.BeeKEM.Security.Flex.Twin
