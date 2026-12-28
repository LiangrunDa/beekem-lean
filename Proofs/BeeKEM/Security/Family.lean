module

public import Proofs.BeeKEM.Security.Indistinguishability
public import Proofs.BeeKEM.Security.Negligible
public import Proofs.BeeKEM.Compatibility

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

def UniformSmall (p : Nat → Nat → ℝ≥0∞) : Prop :=
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → p z k ≤ ε z

namespace UniformSmall

variable {p q : Nat → Nat → ℝ≥0∞}

theorem mono (hq : UniformSmall q) (le : ∀ z k, 1 ≤ k → p z k ≤ q z k) : UniformSmall p := by
  obtain ⟨ε, small, bound⟩ := hq
  exact ⟨ε, small, fun z k hk ↦ (le z k hk).trans (bound z k hk)⟩

theorem add (hp : UniformSmall p) (hq : UniformSmall q) :
    UniformSmall (fun z k ↦ p z k + q z k) := by
  obtain ⟨ε, hε, e⟩ := hp
  obtain ⟨δ, hδ, d⟩ := hq
  exact ⟨_, hε.add hδ, fun z k hk ↦ add_le_add (e z k hk) (d z k hk)⟩

theorem mul_poly {f : Nat → Nat} (hp : UniformSmall p) (hf : PolyBound f) :
    UniformSmall (fun z k ↦ f z * p z k) := by
  obtain ⟨ε, hε, e⟩ := hp
  exact ⟨_, hε.mul_poly hf, fun z k hk ↦ mul_le_mul_right (e z k hk) _⟩

theorem schedule (hp : UniformSmall p) (k : Nat → Nat) (hk : ∀ z, 1 ≤ k z) :
    Negligible (fun z ↦ p z (k z)) := by
  obtain ⟨ε, small, bound⟩ := hp
  exact small.mono fun z ↦ bound z _ (hk z)

theorem iff_schedules :
    UniformSmall p ↔ ∀ k : Nat → Nat, (∀ z, 1 ≤ k z) → Negligible (fun z ↦ p z (k z)) := by
  refine ⟨schedule, fun h ↦ ?_⟩
  let supRate := fun z ↦ ⨆ k : {i : Nat // 1 ≤ i}, p z k.val
  refine ⟨supRate, ?_, fun z k hk ↦ le_iSup (fun i : {i : Nat // 1 ≤ i} ↦ p z i.val) ⟨k, hk⟩⟩
  intro d
  have pick (z : Nat) : ∃ k : Nat, 1 ≤ k ∧ ((z : ℝ≥0∞) ^ d * p z k ≤ 1 →
      ∀ i, 1 ≤ i → (z : ℝ≥0∞) ^ d * p z i ≤ 1) := by
    by_cases all : ∀ i, 1 ≤ i → (z : ℝ≥0∞) ^ d * p z i ≤ 1
    · exact ⟨1, le_rfl, fun _ ↦ all⟩
    · push Not at all
      obtain ⟨i, hi, bad⟩ := all
      exact ⟨i, hi, fun he ↦ (bad.not_ge he).elim⟩
  choose k hk worst using pick
  obtain ⟨l, hl⟩ := h k hk d
  refine ⟨l, fun z hz ↦ ?_⟩
  unfold supRate
  rw [ENNReal.mul_iSup]
  exact iSup_le fun i ↦ worst z (hl z hz) i.val i.property

end UniformSmall

structure Family (U : Type) (Ω S R : Nat → Type) [∀ z, MeasurableSpace (Ω z)] where
  game : ∀ z, Game U (Ω z) (S z) (R z)
  law : ∀ z, Measure (Ω z)
  prob : ∀ z, IsProbabilityMeasure (law z)

namespace Family

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]

attribute [instance] Family.prob

abbrev Players (U : Type) (R : Nat → Type) := ∀ z, Game.Player U (R z)

variable (F : Family U Ω S R) (A : Players U R)

def Observable : Prop :=
  ∀ z k, 1 ≤ k → ∀ b : Bool, MeasurableSet
    {ω | Game.Accept k true ((F.game z).run (A z) k (fun _ ↦ b) ω)}

noncomputable def gap (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal ((F.game z).ki (F.law z) (A z) k)

def Indistinguishable : Prop := F.Observable A ∧ UniformSmall (F.gap A)

def Secure (efficient : Players U R → Prop) : Prop :=
  ∀ a, efficient a → F.Indistinguishable a

variable {F A}

theorem Indistinguishable.negligible (h : F.Indistinguishable A) (κ : Nat → Nat)
    (hk : ∀ z, 1 ≤ κ z) : Negligible (fun z ↦ F.gap A z (κ z)) :=
  h.2.schedule κ hk

theorem no_challenge {n : Nat → Nat} (meas : F.Observable A)
    (budget : ∀ z, (F.game z).Budget (A z) 0 (n z)) :
    F.Indistinguishable A := by
  refine ⟨meas, _, Negligible.zero, fun z k hk ↦ ?_⟩
  simp [gap, Game.ki_no_challenge (μ := F.law z) (budget z) hk]

end Family

abbrev Executions (U : Type) [DecidableEq U] (Ω : Nat → Type) (P : Nat → Suite) :=
  ∀ z, Nat → Bool → Ω z → Sample U (P z)

namespace Executions

variable {U : Type} [DecidableEq U] {Ω : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
  {P : Nat → Suite} (x : Executions U Ω P) (μ : ∀ z, Measure (Ω z))

noncomputable def failure (z k : Nat) (b : Bool) : ℝ≥0∞ := μ z {ω | ¬ (x z k b ω).Correct}

def Correct : Prop :=
  (∀ z, IsProbabilityMeasure (μ z)) ∧
  (∀ z k, 1 ≤ k → ∀ b, MeasurableSet {ω | ¬ (x z k b ω).Correct}) ∧
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ b, x.failure μ z k b ≤ ε z

variable {x μ}

theorem Correct.negligible (h : x.Correct μ) (κ : Nat → Nat) (hk : ∀ z, 1 ≤ κ z)
    (b : Nat → Bool) : Negligible (fun z ↦ x.failure μ z (κ z) (b z)) := by
  obtain ⟨ε, small, bound⟩ := h.2.2
  exact small.mono fun z ↦ bound z _ (hk z) _

end Executions
end Proofs.BeeKEM.Security
