module

public import Proofs.BeeKEM.Security.ReplayCoupling
public import Proofs.BeeKEM.Security.Asymptotic

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory
open scoped ENNReal

namespace ReplayCoupling

variable {U Ω Ω' S T R : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {G : Game U Ω S R} {D : Game U Ω' T R} {μ : Measure Ω} {ν : Measure Ω'}
  {A : Game.Player U R} {κ : Nat} {Ξ : Type*} [MeasurableSpace Ξ]

theorem ki_stability [IsProbabilityMeasure μ] {ρ : Bool → Measure Ξ} {bad : Bool → Set Ξ}
    {l : Bool → Ξ → Ω} {r : Bool → Ξ → Ω'}
    (hl : ∀ b, MeasurePreserving (l b) (ρ b) μ) (hr : ∀ b, MeasurePreserving (r b) (ρ b) ν)
    (left : ∀ b, MeasurableSet {x | Game.Accept κ true (G.run A κ (fun _ ↦ b) x)})
    (right : ∀ b, MeasurableSet {y | Game.Accept κ true (D.run A κ (fun _ ↦ b) y)})
    (pairs : ∀ b, ∀ᵐ z ∂ρ b, z ∉ bad b →
      Coupled G D κ (fun _ ↦ b) (fun _ ↦ b) (l b z) (r b z)) :
    G.ki μ A κ ≤ D.ki ν A κ + (ρ true).real (bad true) + (ρ false).real (bad false) := by
  let p := fun b ↦ G.outputProb μ A κ true (fun _ ↦ b)
  let q := fun b ↦ D.outputProb ν A κ true (fun _ ↦ b)
  have step (b : Bool) : |p b - q b| ≤ (ρ b).real (bad b) := by
    have : IsProbabilityMeasure (ρ b) := by
      constructor
      simpa using (hl b).measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    exact measureReal_gap_le (hl b) (hr b) (left b) (right b)
      ((pairs b).mono fun _ h hn ↦ (h hn).accept A true)
  change |p true - p false| ≤ |q true - q false| + _ + _
  calc
    _ ≤ |p true - q false| + |q false - p false| := abs_sub_le _ _ _
    _ ≤ (|p true - q true| + |q true - q false|) + |q false - p false| :=
      add_le_add (abs_sub_le _ _ _) le_rfl
    _ ≤ _ := by
      rw [add_comm |p true - q true|, abs_sub_comm (q false)]
      exact add_le_add (add_le_add le_rfl (step true)) (step false)

end ReplayCoupling

namespace Family

variable {U : Type} {Ω Ω' S T R : Nat → Type}
  [∀ z, MeasurableSpace (Ω z)] [∀ z, MeasurableSpace (Ω' z)]

structure Replay (F : Family U Ω S R) (D : Family U Ω' T R) where
  joint : ∀ z, Nat → Bool → Measure (Ω z × Ω' z)
  bad : ∀ z, Nat → Bool → Set (Ω z × Ω' z)
  left : ∀ z k, 1 ≤ k → ∀ b, MeasurePreserving Prod.fst (joint z k b) (F.law z)
  right : ∀ z k, 1 ≤ k → ∀ b, MeasurePreserving Prod.snd (joint z k b) (D.law z)
  away : ∀ z k, 1 ≤ k → ∀ b, ∀ᵐ t ∂joint z k b, t ∉ bad z k b →
    ReplayCoupling.Coupled (F.game z) (D.game z) k (fun _ ↦ b) (fun _ ↦ b) t.1 t.2

namespace Replay

variable {F : Family U Ω S R} {D : Family U Ω' T R} {A : Players U R} (x : Replay F D)

noncomputable def error (b : Bool) (z k : Nat) : ℝ≥0∞ := x.joint z k b (x.bad z k b)

theorem ki_le (left : F.Observable A) (right : D.Observable A) (z k : Nat) (hk : 1 ≤ k) :
    (F.game z).ki (F.law z) (A z) k ≤ (D.game z).ki (D.law z) (A z) k +
      (x.error true z k).toReal + (x.error false z k).toReal :=
  ReplayCoupling.ki_stability (ρ := x.joint z k) (bad := x.bad z k)
    (l := fun _ ↦ Prod.fst) (r := fun _ ↦ Prod.snd) (x.left z k hk) (x.right z k hk)
    (left z k hk) (right z k hk) (x.away z k hk)

theorem gap_le (left : F.Observable A) (right : D.Observable A) (z k : Nat) (hk : 1 ≤ k) :
    F.gap A z k ≤ D.gap A z k + x.error true z k + x.error false z k := by
  apply (ENNReal.ofReal_le_ofReal (x.ki_le left right z k hk)).trans
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ENNReal.ofReal_toReal_le))
    ENNReal.ofReal_toReal_le)

theorem indistinguishable (left : F.Observable A) (small : ∀ b, UniformSmall (x.error b))
    (secure : D.Indistinguishable A) : F.Indistinguishable A :=
  ⟨left, ((secure.2.add (small true)).add (small false)).mono (x.gap_le left secure.1)⟩

theorem secure {admissible : Players U R → Prop}
    (left : ∀ a, admissible a → F.Observable a) (small : ∀ b, UniformSmall (x.error b))
    (source : D.Secure admissible) : F.Secure admissible :=
  fun a ha ↦ x.indistinguishable (left a ha) small (source a ha)

end Replay

theorem secure_of_replay {F : Family U Ω S R} {D : Family U Ω' T R}
    {admissible : Players U R → Prop} (source : D.Secure admissible)
    (pair : ∀ a, admissible a → F.Observable a ∧ ∃ x : Replay F D,
      ∀ b, UniformSmall (x.error b)) : F.Secure admissible := by
  intro a ha
  obtain ⟨obs, x, small⟩ := pair a ha
  exact x.indistinguishable obs small (source a ha)

end Family
end Proofs.BeeKEM.Security
