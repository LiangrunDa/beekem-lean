module

public import Proofs.BeeKEM.Security.ExportSampler

@[expose] public section

namespace Proofs.BeeKEM.Security.Export

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev Random (P : Nat → Suite) (W : Nat → Type) (h N : Nat → Nat) :=
  fun z ↦ Pool.Sim (P z) (W z) (h z) (N z)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Linear.Plans P W n h N Q) (F : Linear.Finals P W n h N Q)

def terminal (enc : ∀ z, (P z).DK → Bits (n z)) : NikePrograms P (Random P W h N) :=
  fun z k ↦ observer (F z k) (enc z)

theorem admissible (enc : ∀ z, (P z).DK → Bits (n z)) :
    HKR.Admissible (terminal F enc) :=
  ⟨fun _ ↦ 1, PolyBound.const 1, fun z k _ ↦ allows (F z k) (enc z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))
    (enc : ∀ z, (P z).DK → Bits (n z))

noncomputable def batch (h N : Nat → Nat) (len : ∀ z, (P z).SK → Nat) :
    Batch.Sources P (Random P W h N) where
  seed z := Pool.simulation (S z) (h z) (N z)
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
  uniform : ∀ z, MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (n z))
  nike : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Linear.testH (D z k) (S z))|)
  cipher : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (Linear.testE (D z k) (S z))|)
  output : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testOut (F z k) (S z) (enc z))|)

variable {fastH : NikePrograms P (Wave.Random P W n h N) → Prop}
    {fastE : SePrograms P (Wave.Random P W n h N) → Prop}
    {fastO : NikePrograms P (Random P W h N) → Prop}
    {len : ∀ z, (P z).SK → Nat}

theorem terminal_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (terminal F enc z k).gap ((batch S h N len).nikeGame z) =
      |diff (testOut (F z k) (S z) (enc z))| := by
  change |(observer (F z k) (enc z)).prob (hkr (tapes (S z) (h z) (N z))) true -
    (observer (F z k) (enc z)).prob (hkr (tapes (S z) (h z) (N z))) false| = _
  rw [observer_prob, observer_prob]
  rfl

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (law : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (n z)))
    (hk : Averaging.Secure (Wave.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (se : Averaging.Secure (Wave.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (out : Averaging.Secure (batch S h N len).nikeGame
      (fun a ↦ fastO a ∧ HKR.Admissible a))
    (allowedH : fastH (Linear.left D)) (allowedE : fastE (Linear.right D))
    (allowedO : fastO (terminal F enc)) : Small D F S enc := by
  obtain ⟨legalH, legalE⟩ := Linear.admissible D len pn fixed
  refine ⟨root, law, (hk _ ⟨allowedH, legalH⟩).mono ?_,
    (se _ ⟨allowedE, legalE⟩).mono ?_, (out _ ⟨allowedO, admissible F enc⟩).mono ?_⟩
  · intro z k _
    rw [Linear.left_gap]
  · intro z k _
    rw [Linear.right_gap]
  · intro z k _
    rw [terminal_gap]

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

variable {D F S enc} [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem Small.reduce (small : Small D F S enc) (pq : PolyBound Q) (ph : PolyBound h)
    (p : Linear.Rates) (step : ∀ z k, 1 ≤ k → ∀ j b,
      p z k j.val b = (D z k j b).prob (S z) 0 true ∧
      p z k (j.val+1) b = (D z k j b).prob (S z) (h z) true)
    (last : ∀ z k, 1 ≤ k → diff (p z k (Q z)) = ∑ i, diff (derivedProb (F z k i) (S z) (enc z))) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |diff (p z k 0)|) := by
  obtain ⟨root, law, a, b, c⟩ := small
  have poly := ((PolyBound.const 2).mul pq).mul ph
  refine (((a.add b).mul_poly poly).add (c.mul_poly pq)).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (bound (D z k) (F z k) (S z) (enc z) (p z k) (root z) (law z)
      (step z k hk) (last z k hk))).trans
  apply ENNReal.ofReal_add_le.trans
  have cast : 2 * (Q z : ℝ) * h z = ((2 * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact add_le_add (mul_le_mul_right ENNReal.ofReal_add_le _) le_rfl

theorem Small.indistinguishable {U : Type} {Ω T R : Nat → Type}
    [∀ z, MeasurableSpace (Ω z)] {G : Family U Ω T R} {A : Family.Players U R}
    (small : Small D F S enc) (pq : PolyBound Q) (ph : PolyBound h) (obs : G.Observable A)
    (p : Linear.Rates) (step : ∀ z k, 1 ≤ k → ∀ j b,
      p z k j.val b = (D z k j b).prob (S z) 0 true ∧
      p z k (j.val+1) b = (D z k j b).prob (S z) (h z) true)
    (last : ∀ z k, 1 ≤ k → diff (p z k (Q z)) = ∑ i, diff (derivedProb (F z k i) (S z) (enc z)))
    (start : ∀ z k, 1 ≤ k → (G.game z).ki (G.law z) (A z) k = |diff (p z k 0)|) :
    G.Indistinguishable A :=
  ⟨obs, (small.reduce pq ph p step last).mono fun z k hk ↦ by
    rw [Family.gap, start z k hk]⟩

end Proofs.BeeKEM.Security.Export
