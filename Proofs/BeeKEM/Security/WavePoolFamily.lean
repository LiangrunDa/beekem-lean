module

public import Proofs.BeeKEM.Security.WavePoolSampler

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Batch.Pool Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ z, Nat → Cells (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Random (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  fun z ↦ Pool.Private (P z) (W z) (n z) (h z) (N z)

abbrev PublicSide (P : Nat → Suite) (W : Nat → Type) (h N : Nat → Nat) :=
  fun z ↦ Side (P z) (W z) (h z) (N z)

abbrev Observers (P : Nat → Suite) (n : Nat → Nat) (X : Nat → Type) :=
  ∀ z, Nat → PublicProgram (P z) (n z) (X z)

variable {P : Nat → Suite} {W X : Nat → Type} {n h N Q : Nat → Nat}
    (D : Plans P W n h N Q)

def left : NikePrograms P (Random P W n h N) := fun z k ↦ nike (D z k)
def right : SePrograms P (Random P W n h N) := fun z k ↦ se (D z k)
def terminal : Observers P n (PublicSide P W h N) := fun z k ↦ publicProgram (D z k)

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (same : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  ⟨⟨N, pn, fun z k _ ↦ nike_allows (D z k)⟩,
   ⟨N, pn, fun z k _ ↦ se_allows (D z k) (len z) (same z)⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]

def OutputSecure [∀ z, MeasurableSpace (X z)] (ρ : ∀ z, Measure (Root.Origin (P z)))
    (e : ∀ z, (P z).SK ↪ Bits (n z)) (μ : ∀ z, Measure (X z))
    (allowed : Observers P n X → Prop) : Prop :=
  ∀ a, allowed a → UniformSmall (fun z k ↦
    ENNReal.ofReal |diff (outputGame (ρ z) (e z) (μ z) (a z k))|)

variable [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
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

def Small : Prop :=
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testH (D z k) (S z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testE (D z k) (S z))|) ∧
  UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testOut (D z k) (S z))|)

variable {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W h N) → Prop}
    {len : ∀ z, (P z).SK → Nat} {e : ∀ z, (P z).SK ↪ Bits (n z)}

theorem left_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (left D z k).gap ((batch S n h N len).nikeGame z) = |diff (testH (D z k) (S z))| := by
  change |(nike (D z k)).prob (hkr (tapes (S z) (n z) (h z) (N z))) true -
    (nike (D z k)).prob (hkr (tapes (S z) (n z) (h z) (N z))) false| = _
  rw [nike_prob, nike_prob]
  rfl

theorem right_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (right D z k).gap ((batch S n h N len).encryptionGame z) = |diff (testE (D z k) (S z))| := by
  change |(se (D z k)).prob (cpa (tapes (S z) (n z) (h z) (N z))) true -
    (se (D z k)).prob (cpa (tapes (S z) (n z) (h z) (N z))) false| = _
  rw [se_prob, se_prob]
  rfl

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (same : ∀ z k, 1 ≤ k → ∀ i, (D z k i i true).encode = e z)
    (hk : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (root : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (S z) (h z) (N z) (Q z)) fastO)
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) (allowedO : fastO (terminal D)) :
    Small D S := by
  obtain ⟨legalH, legalE⟩ := admissible D len pn fixed
  refine ⟨(hk _ ⟨allowedH, legalH⟩).mono ?_, (enc _ ⟨allowedE, legalE⟩).mono ?_,
    (root _ allowedO).mono ?_⟩
  · intro z k _
    rw [left_gap]
  · intro z k _
    rw [right_gap]
  · intro z k pos
    rw [terminal, outputGame_eq (D z k) (S z) (same z k pos)]

variable {D S} [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

abbrev Rates (Q : Nat → Nat) := ∀ z, Nat → Fin (Q z) → Nat → Bool → ℝ

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h)
    (p : Rates Q) (step : ∀ z k, 1 ≤ k → ∀ i j, j < i → ∀ b,
      p z k i j.val b = (D z k i j b).prob (S z) 0 true ∧
      p z k i (j.val+1) b = (D z k i j b).prob (S z) (h z) true)
    (last : ∀ z k, 1 ≤ k → ∀ i b, p z k i i.val b = (D z k i i true).prob (S z) 0 b) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |∑ i, diff (p z k i 0)|) := by
  obtain ⟨a, b, c⟩ := small
  have poly := ((PolyBound.const 2).mul (pq.mul pq)).mul ph
  refine (((a.add b).mul_poly poly).add (c.mul_poly pq)).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (bound (D z k) (S z) (p z k) (step z k hk) (last z k hk))).trans
  apply ENNReal.ofReal_add_le.trans
  have cast : 2 * (Q z : ℝ)^2 * h z = ((2 * (Q z * Q z) * h z : Nat) : ℝ) := by
    simp [pow_two]
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact add_le_add (mul_le_mul_right ENNReal.ofReal_add_le _) le_rfl

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {F : Family U Ω T R} {A : Family.Players U R}
    (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h) (obs : F.Observable A)
    (p : Rates Q) (step : ∀ z k, 1 ≤ k → ∀ i j, j < i → ∀ b,
      p z k i j.val b = (D z k i j b).prob (S z) 0 true ∧
      p z k i (j.val+1) b = (D z k i j b).prob (S z) (h z) true)
    (last : ∀ z k, 1 ≤ k → ∀ i b, p z k i i.val b = (D z k i i true).prob (S z) 0 b)
    (start : ∀ z k, 1 ≤ k → (F.game z).ki (F.law z) (A z) k = |∑ i, diff (p z k i 0)|) :
    F.Indistinguishable A :=
  ⟨obs, (small.reduce pq ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end Proofs.BeeKEM.Security.Wave
