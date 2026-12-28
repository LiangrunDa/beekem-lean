module

public import Proofs.BeeKEM.Security.RawSampler
public import Proofs.BeeKEM.Security.WavePoolFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev Plans (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ z, Nat → Grid (P z) (W z) (n z) (h z) (N z) (Q z)

abbrev Random (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  fun z ↦ Private (P z) (W z) (n z) (h z) (N z)

abbrev PublicSide (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  fun z ↦ PublicTape (P z) (W z) (n z) (h z) (N z)

abbrev Rates (Q : Nat → Nat) := ∀ z, Nat → Fin (Q z) → Nat → Bool → ℝ

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Plans P W n h N Q)

def left : NikePrograms P (Random P W n h N) := fun z k ↦ nike (twin (D z k))
def right : SePrograms P (Random P W n h N) := fun z k ↦ se (twin (D z k))

def terminal : Wave.Observers P n (PublicSide P W n h N) :=
  fun z k ↦ publicProgram (twin (D z k))

theorem admissible (len : ∀ z, (P z).SK → Nat) (pn : PolyBound N)
    (fixed : ∀ z x y, len z x = len z y) :
    HKR.Admissible (left D) ∧ CPA.Admissible len (right D) :=
  ⟨⟨N, pn, fun z k _ ↦ nike_allows (twin (D z k))⟩,
   ⟨N, pn, fun z k _ ↦ se_allows (twin (D z k)) (len z) (fixed z)⟩⟩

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
  align : ∀ z k, 1 ≤ k → ∀ i j b, (D z k i j b).Aligned
  final : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testOut (twin (D z k)) (S z))|)
  keys : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testH (twin (D z k)) (S z))|)
  cipher : UniformSmall (fun z k ↦ ENNReal.ofReal |diff (testE (twin (D z k)) (S z))|)

variable {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {fastO : Wave.Observers P n (PublicSide P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat} {e : ∀ z, (P z).SK ↪ Bits (n z)}

theorem left_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (left D z k).gap ((batch S n h N len).nikeGame z) = |diff (testH (twin (D z k)) (S z))| := rfl

theorem right_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat) :
    (right D z k).gap ((batch S n h N len).encryptionGame z) = |diff (testE (twin (D z k)) (S z))| := rfl

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (align : ∀ z k, 1 ≤ k → ∀ i j b, (D z k i j b).Aligned)
    (same : ∀ z k, 1 ≤ k → ∀ i j b, (D z k i j b).encode = e z)
    (hk : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (out : Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (S z) (n z) (h z) (N z) (Q z * Q z)) fastO)
    (allowedH : fastH (left D)) (allowedE : fastE (right D)) (allowedO : fastO (terminal D)) :
    Small D S := by
  obtain ⟨legalH, legalE⟩ := admissible D len pn fixed
  refine ⟨root, align, (out _ allowedO).mono ?_, hk _ ⟨allowedH, legalH⟩, enc _ ⟨allowedE, legalE⟩⟩
  intro z k pos
  have unif : ∀ l b, (twin (D z k) l b).encode = e z :=
    fun _ _ ↦ same z k pos _ _ _
  rw [terminal, outputGame_eq _ (S z) unif]

variable {D S}

theorem Small.reduce (small : Small D S) (pq : PolyBound Q) (ph : PolyBound h)
    (p : Rates Q) (step : ∀ z k, 1 ≤ k → ∀ i j b,
      p z k i j.val b = (D z k i j b).prob (S z) 0 ∧
      p z k i (j.val+1) b = (D z k i j b).prob (S z) (h z))
    (last : ∀ z k, 1 ≤ k → ∀ i, diff (p z k i (Q z)) = 0) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |∑ i, diff (p z k i 0)|) := by
  have poly := (((PolyBound.const 2).mul pq).mul pq).mul ph
  refine (((small.keys.add small.cipher).add small.final).mul_poly poly).mono fun z k hk ↦ ?_
  apply (ENNReal.ofReal_le_ofReal
    (twin_bound (D z k) (S z) (p z k) (small.independent z) (small.align z k hk)
      (step z k hk) (last z k hk))).trans
  have cast : 2 * (Q z : ℝ) * Q z * h z = ((2 * Q z * Q z * h z : Nat) : ℝ) := by
    simp
  rw [cast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_add_le.trans
    (add_le_add ENNReal.ofReal_add_le le_rfl)) _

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

end Proofs.BeeKEM.Security.Raw
