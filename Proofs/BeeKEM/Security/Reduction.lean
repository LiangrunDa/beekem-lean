module

public import Proofs.BeeKEM.Security.Asymptotic
public import Proofs.BeeKEM.Security.AveragingLaw

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

namespace Averaging

structure Sampler (B : Type*) where
  challenges : Nat
  layers : Nat
  active : Nat → Nat
  table : Plan B

variable {B : Type*} {Ω : Type} [MeasurableSpace Ω]

noncomputable def Sampler.prob (s : Sampler B) (H : B → Bool → ℝ) (bit : Bool) : ℝ :=
  uniform H s.challenges s.layers s.active s.table bit

noncomputable def Sampler.gap (s : Sampler B) (H : B → Bool → ℝ) : ℝ :=
  |s.prob H true - s.prob H false|

theorem Sampler.law (s : Sampler B) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {call : B → Bool → Ω → Bool} (meas : ∀ a b, Measurable (call a b)) (bit : Bool) :
    s.prob (primitiveProb μ call) bit =
      ((draw s.challenges s.layers).prod μ).real
        {w | run s.challenges s.layers s.active s.table call bit w = true} :=
  (run_law meas _ _ _ _ _).symm

abbrev Programs (B : Nat → Type*) := ∀ z, Nat → Sampler (B z)

def Secure {T : Nat → Type*} (H : ∀ z, T z → Bool → ℝ)
    (allowed : Programs T → Prop) : Prop :=
  ∀ p, allowed p → UniformSmall (fun z k ↦ ENNReal.ofReal ((p z k).gap (H z)))

end Averaging

structure Reduction (B C : Nat → Type*) where
  challenges : Nat → Nat
  adds : Nat → Nat
  height : Nat → Nat → Nat → Nat
  nike : ∀ z, Nat → Averaging.Plan (B z)
  se : ∀ z, Nat → Averaging.Plan (C z)

variable {U : Type} {Ω S R : Nat → Type} [∀ z, MeasurableSpace (Ω z)]
  {B C : Nat → Type*} {H : ∀ z, B z → Bool → ℝ} {E : ∀ z, C z → Bool → ℝ}
  {F : Family U Ω S R} {A : Family.Players U R} {D : Reduction B C}

namespace Reduction

def left (D : Reduction B C) : Averaging.Programs B := fun z k ↦
  ⟨D.challenges z, Nat.clog 2 (D.adds z + 2), D.height z k, D.nike z k⟩

def right (D : Reduction B C) : Averaging.Programs C := fun z k ↦
  ⟨D.challenges z, Nat.clog 2 (D.adds z + 2), D.height z k, D.se z k⟩

structure Valid (D : Reduction B C) (F : Family U Ω S R) (A : Family.Players U R)
    (H : ∀ z, B z → Bool → ℝ) (E : ∀ z, C z → Bool → ℝ) : Prop where
  measurable : F.Observable A
  polyChallenges : PolyBound D.challenges
  polyAdds : PolyBound D.adds
  budget : ∀ z, (F.game z).Budget (A z) (D.challenges z) (D.adds z)
  path : ∀ z k, 1 ≤ k → (F.game z).AveragedPaths (F.law z) (A z) k (D.challenges z)
    (D.adds z) (H z) (E z) (D.height z k) (D.nike z k) (D.se z k)

theorem Valid.bound (v : D.Valid F A H E) (z k : Nat) (hk : 1 ≤ k) :
    (F.game z).ki (F.law z) (A z) k ≤
      2 * (D.challenges z : ℝ) * (Nat.clog 2 (D.adds z + 2) : ℝ) *
        ((D.left z k).gap (H z) + (D.right z k).gap (E z)) :=
  Game.averaged_ki (v.budget z) hk (v.path z k hk)

theorem Valid.indistinguishable (v : D.Valid F A H E)
    (nike : UniformSmall (fun z k ↦ ENNReal.ofReal ((D.left z k).gap (H z))))
    (se : UniformSmall (fun z k ↦ ENNReal.ofReal ((D.right z k).gap (E z)))) :
    F.Indistinguishable A :=
  Family.of_bound v.measurable v.polyChallenges v.polyAdds v.bound nike se

end Reduction

theorem Family.secure_of_reduction
    {efficient : Family.Players U R → Prop}
    {allowedH : Averaging.Programs B → Prop} {allowedE : Averaging.Programs C → Prop}
    (nike : Averaging.Secure H allowedH) (se : Averaging.Secure E allowedE)
    (compile : ∀ a, efficient a → ∃ d : Reduction B C,
      d.Valid F a H E ∧ allowedH d.left ∧ allowedE d.right) :
    F.Secure efficient := by
  intro a ha
  obtain ⟨d, valid, left, right⟩ := compile a ha
  exact valid.indistinguishable (nike _ left) (se _ right)

end Proofs.BeeKEM.Security
