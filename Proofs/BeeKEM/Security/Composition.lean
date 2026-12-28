module

public import Proofs.BeeKEM.Security.Programs
public import Proofs.BeeKEM.Security.BatchLaw
public import Proofs.BeeKEM.Security.Reliability
public import Proofs.BeeKEM.Security.RealLayer
public import Proofs.BeeKEM.Security.IdealSecret

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

open MeasureTheory

structure Blueprint (P : Nat → Suite) (W : Nat → Type) where
  challenges : Nat → Nat
  adds : Nat → Nat
  rows : ∀ z, Nat → Rows (P z) (W z)

variable {P : Nat → Suite} {W : Nat → Type}

def Blueprint.compile (b : Blueprint P W) :
    Reduction (fun z ↦ HKR (P z) (W z)) (fun z ↦ CPA (P z) (W z)) where
  challenges := b.challenges
  adds := b.adds
  height z k := height (b.rows z k)
  nike z k := left (b.rows z k)
  se z k := right (b.rows z k)

abbrev NikePrograms (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ HKR (P z) (W z))

abbrev SePrograms (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ CPA (P z) (W z))

def HKR.Admissible (a : NikePrograms P W) : Prop :=
  ∃ q, PolyBound q ∧ ∀ z k, 1 ≤ k → (a z k).Allows (fun b ↦ b.count ≤ q z)

def CPA.Admissible (length : ∀ z, (P z).SK → Nat) (a : SePrograms P W) : Prop :=
  ∃ q, PolyBound q ∧ ∀ z k, 1 ≤ k →
    (a z k).Allows (fun d ↦ d.count ≤ q z ∧ d.EqualLength (length z))

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
  [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
  [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
  [∀ z, MeasurableSpace (P z).Coins]

structure Sources (P : Nat → Suite) (W : Nat → Type)
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] where
  seed : ∀ z, Measure (W z)
  pairs : ∀ z, Measure (Pair (P z))
  symmetric : ∀ z, Measure (P z).DK
  encryption : ∀ z, Measure (P z).Coins
  length : ∀ z, (P z).SK → Nat
  seed_prob : ∀ z, IsProbabilityMeasure (seed z)
  pairs_prob : ∀ z, IsProbabilityMeasure (pairs z)
  sym_prob : ∀ z, IsProbabilityMeasure (symmetric z)
  enc_prob : ∀ z, IsProbabilityMeasure (encryption z)

namespace Sources

attribute [instance] seed_prob pairs_prob sym_prob enc_prob

variable (p : Sources P W)

noncomputable def tapes (z r : Nat) : Measure (Tape (P z) (W z) r) :=
  law (P := P z) (p.seed z) (p.pairs z) (p.symmetric z) (p.encryption z) r

instance (z r : Nat) : IsProbabilityMeasure (p.tapes z r) := by
  unfold tapes
  infer_instance

noncomputable def nikeGame (z : Nat) := hkr (p.tapes z)
noncomputable def encryptionGame (z : Nat) := cpa (p.tapes z)

end Sources

variable {b : Blueprint P W} {F : Family U Ω S R} {A : Family.Players U R}
  {p : Sources P W}

structure Blueprint.Models (b : Blueprint P W) (p : Sources P W)
    (F : Family U Ω S R) (A : Family.Players U R) : Prop where
  observable : F.Observable A
  polyChallenges : PolyBound b.challenges
  polyAdds : PolyBound b.adds
  budget : ∀ z, (F.game z).Budget (A z) (b.challenges z) (b.adds z)
  legal : ∀ z k, 1 ≤ k → Legal (b.rows z k) (b.challenges z) (p.length z) (b.adds z + 1)
  depth : ∀ z k, 1 ≤ k → ∀ i < b.challenges z,
    height (b.rows z k) i ≤ Nat.clog 2 (b.adds z + 2)
  localViews : ∀ z k, 1 ≤ k →
    Presents (b.rows z k) (F.game z) (F.law z) (p.tapes z) (A z) (b.challenges z) k

namespace Blueprint.Models

theorem reduction (h : b.Models p F A) :
    b.compile.Valid F A p.nikeGame p.encryptionGame where
  measurable := h.observable
  polyChallenges := h.polyChallenges
  polyAdds := h.polyAdds
  budget := h.budget
  path z k hk := (h.localViews z k hk).paths (h.depth z k hk)

theorem admissible (h : b.Models p F A) :
    HKR.Admissible b.compile.left ∧ CPA.Admissible p.length b.compile.right := by
  have poly := h.polyAdds.add (PolyBound.const 1)
  exact ⟨⟨_, poly, fun z k hk ↦ (h.legal z k hk).left_ok _⟩,
    ⟨_, poly, fun z k hk ↦ (h.legal z k hk).right_ok _⟩⟩

theorem bound (h : b.Models p F A) (z k : Nat) (hk : 1 ≤ k) :
    (F.game z).ki (F.law z) (A z) k ≤
      2 * (b.challenges z : ℝ) * (Nat.clog 2 (b.adds z + 2) : ℝ) *
        ((b.compile.left z k).gap (hkr (p.tapes z)) +
          (b.compile.right z k).gap (cpa (p.tapes z))) :=
  h.reduction.bound z k hk

end Blueprint.Models

variable {efficient : Family.Players U R → Prop}
  {fastH : NikePrograms P W → Prop} {fastE : SePrograms P W → Prop}

theorem secure
    (nike : Averaging.Secure p.nikeGame (fun a ↦ fastH a ∧ HKR.Admissible a))
    (se : Averaging.Secure p.encryptionGame (fun a ↦ fastE a ∧ CPA.Admissible p.length a))
    (localize : ∀ a, efficient a → ∃ d : Blueprint P W,
      d.Models p F a ∧ fastH d.compile.left ∧ fastE d.compile.right) :
    F.Secure efficient := by
  apply Family.secure_of_reduction nike se
  intro a ha
  obtain ⟨d, h, left, right⟩ := localize a ha
  exact ⟨d.compile, h.reduction, ⟨left, h.admissible.1⟩, ⟨right, h.admissible.2⟩⟩

end Proofs.BeeKEM.Security.Batch
