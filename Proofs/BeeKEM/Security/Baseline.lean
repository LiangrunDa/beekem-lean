module

public import Proofs.BeeKEM.Security.Main

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory

variable {U Ω R S : Type} {B C : Type*} [MeasurableSpace Ω]
  (G : Game U Ω S R) (μ : Measure Ω) [IsProbabilityMeasure μ]

def oneChallenge (u : U) : Player U R := fun _ ↦
  .ask (.create u []) fun _ ↦ .ask (.update u) fun _ ↦
    .ask (.challenge u 2) fun _ ↦ .stop true

omit [MeasurableSpace Ω] in
theorem one_log (u : U) (κ : Nat) (w : Nat → Bool) (ω : Ω) :
    let t := G.run (oneChallenge u) κ w ω
    challengeCount t.log = 1 ∧ addCount t.log = 0 ∧ BeePred t.dag κ t.log ∧ t.guess = true := by
  simp [run, oneChallenge, execute, Transcript.record, Request.record, BeePred,
    challengeCount, addCount, List.countP_cons, Query.isChallenge, Query.isAdd]

theorem one_baseline (u : U) (κ : Nat) :
    1 / 2 ≤ G.advantage μ (oneChallenge u) κ := by
  have h : G.success μ (oneChallenge u) κ true = 1 := by
    have event : {ω | Wins κ true (G.run (oneChallenge u) κ (fun _ ↦ true) ω)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      obtain ⟨_, _, hs, hg⟩ := G.one_log u κ (fun _ ↦ true) ω
      exact ⟨hs, .inr hg⟩
    simp [success, event]
  rw [advantage, h]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right measureReal_nonneg) zero_le_two

theorem exactly_one_refuted (u : U) (nike : B → ℝ) (se : C → ℝ) :
    ¬ (∀ (A : Player U R) (n : Nat),
      (∀ κ, 1 ≤ κ → ∀ b ω,
        let qs := (G.run A κ (fun _ ↦ b) ω).log
        challengeCount qs = 1 ∧ addCount qs ≤ n) →
      ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
        G.advantage μ A κ ≤ 2 * (Nat.clog 2 (n+1) : ℝ) * (nike b + se a)) := by
  intro claim
  have counts (κ : Nat) (_ : 1 ≤ κ) (b : Bool) (ω : Ω) :
      let qs := (G.run (oneChallenge u) κ (fun _ ↦ b) ω).log
      challengeCount qs = 1 ∧ addCount qs ≤ 0 := by
    obtain ⟨h₁, h₂, _⟩ := G.one_log u κ (fun _ ↦ b) ω
    exact ⟨h₁, h₂.le⟩
  obtain ⟨b, a, h⟩ := claim _ 0 counts
  have impossible := (G.one_baseline μ u 1).trans (h 1 le_rfl)
  norm_num at impossible

theorem positive_budget_floor (u : U) (nike : B → ℝ) (se : C → ℝ)
    (h : ∀ A, G.Budget A 1 1 → ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
      G.advantage μ A κ ≤
        2 * (1 : ℝ) * (Nat.clog 2 (1+1) : ℝ) * (nike b + se a)) :
    ∃ b : B, ∃ a : C, 1 / 4 ≤ nike b + se a := by
  have budget : G.Budget (oneChallenge u) 1 1 := by
    intro κ _ b ω
    obtain ⟨h₁, h₂, _⟩ := G.one_log u κ (fun _ ↦ b) ω
    exact ⟨h₁.le, h₂.le.trans (by decide)⟩
  obtain ⟨b, a, bound⟩ := h _ budget
  have le := (G.one_baseline μ u 1).trans (bound 1 le_rfl)
  have d : Nat.clog 2 (1+1) = 1 := by decide
  rw [d, Nat.cast_one, mul_one, mul_one, mul_comm] at le
  refine ⟨b, a, ?_⟩
  rw [show (1 : ℝ) / 4 = 1 / 2 / 2 by norm_num]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr le

end Proofs.BeeKEM.Security.Game
