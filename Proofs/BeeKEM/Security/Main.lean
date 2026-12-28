module

public import Proofs.BeeKEM.Security.Game
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory

variable {U Ω R S : Type} {B C : Type*} [MeasurableSpace Ω]
  (G : Game U Ω S R) (μ : Measure Ω)

def MainClaim (nike : B → ℝ) (se : C → ℝ) : Prop :=
  ∀ (A : Player U R) (c n : Nat), G.Budget A c n →
    ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
      G.advantage μ A κ ≤ 2 * (c : ℝ) * (Nat.clog 2 (n+1) : ℝ) * (nike b + se a)

def SingleClaim (nike : B → ℝ) (se : C → ℝ) : Prop :=
  ∀ (A : Player U R) (n : Nat), G.Budget A 1 n →
    ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
      G.advantage μ A κ ≤ 2 * (Nat.clog 2 (n+1) : ℝ) * (nike b + se a)

def constant (b : Bool) : Player U R := fun _ ↦ .stop b

omit [MeasurableSpace Ω] in
theorem constant_budget (b : Bool) (c n : Nat) : G.Budget (constant b) c n := by
  intro κ _ bit ω
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

omit [MeasurableSpace Ω] in
theorem constant_event (κ : Nat) (b bit : Bool) (ω : Ω) :
    Wins κ bit (G.run (constant b) κ (fun _ ↦ bit) ω) ↔ b = bit := by
  simp [Wins, run, constant, execute]

variable [IsProbabilityMeasure μ]

theorem constant_success (κ : Nat) (b bit : Bool) :
    G.success μ (constant b) κ bit = if b = bit then 1 else 0 := by
  unfold success
  simp_rw [constant_event]
  by_cases he : b = bit <;> simp [he]

theorem constant_advantage (b : Bool) (κ : Nat) :
    G.advantage μ (constant b) κ = 1 / 2 := by
  cases b <;> simp [advantage, constant_success]

theorem baseline {f : Nat → Nat → Nat → ℝ}
    (h : ∀ (A : Player U R) c n, G.Budget A c n →
      ∀ κ, 1 ≤ κ → G.advantage μ A κ ≤ f c n κ)
    (c n κ : Nat) (hk : 1 ≤ κ) : 1 / 2 ≤ f c n κ := by
  rw [← G.constant_advantage μ false κ]
  exact h _ c n (G.constant_budget false c n) κ hk

theorem main_refuted (nike : B → ℝ) (se : C → ℝ) : ¬ G.MainClaim μ nike se := by
  intro claim
  obtain ⟨b, a, h⟩ := claim _ 0 3 (G.constant_budget false 0 3)
  have impossible := h 1 le_rfl
  rw [constant_advantage] at impossible
  norm_num at impossible

theorem single_refuted (nike : B → ℝ) (se : C → ℝ) : ¬ G.SingleClaim μ nike se := by
  intro claim
  obtain ⟨b, a, h⟩ := claim _ 0 (G.constant_budget false 1 0)
  have impossible := h 1 le_rfl
  have log : Nat.clog 2 (0 + 1) = 0 := by decide
  rw [constant_advantage, log] at impossible
  norm_num at impossible

end Proofs.BeeKEM.Security.Game
