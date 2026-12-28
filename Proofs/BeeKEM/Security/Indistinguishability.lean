module

public import Proofs.BeeKEM.Security.Challenge
public import Proofs.BeeKEM.Security.Baseline

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory

variable {U Ω S R : Type} [MeasurableSpace Ω]
  {G : Game U Ω S R} {μ : Measure Ω} {A : Player U R} {κ c n : Nat}

noncomputable def ki (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (κ : Nat) : ℝ :=
  |G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false)|

theorem ki_nonneg : 0 ≤ G.ki μ A κ := abs_nonneg _

theorem ki_le_one [IsProbabilityMeasure μ] : G.ki μ A κ ≤ 1 := by
  apply abs_sub_le_iff.mpr
  exact ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem ki_eq_zero_iff :
    G.ki μ A κ = 0 ↔
      G.outputProb μ A κ true (fun _ ↦ true) = G.outputProb μ A κ true (fun _ ↦ false) :=
  abs_eq_zero.trans sub_eq_zero

@[simp] theorem ki_constant (G : Game U Ω S R) (μ : Measure Ω) (κ : Nat) (b : Bool) :
    G.ki μ (constant b) κ = 0 := by
  rw [ki_eq_zero_iff]
  rfl

theorem ki_no_challenge (budget : G.Budget A 0 n) (hk : 1 ≤ κ) : G.ki μ A κ = 0 := by
  rw [ki_eq_zero_iff, ← cut_constant budget hk, ← cut_constant budget hk false]
  exact cut_limited _ _ fun _ h ↦ (Nat.not_lt_zero _ h).elim

@[simp] theorem ki_oneChallenge (G : Game U Ω S R) (μ : Measure Ω) (κ : Nat) (u : U) :
    G.ki μ (oneChallenge u) κ = 0 := by
  rw [ki_eq_zero_iff]
  have h (b : Bool) (ω : Ω) : Accept κ true (G.run (oneChallenge u) κ (fun _ ↦ b) ω) :=
    (G.one_log u κ (fun _ ↦ b) ω).2.2
  simp [outputProb, h]

theorem ki_congr {T : Type} {D : Game U Ω T R} {B : Player U R}
    (same : ∀ b ω, Accept κ true (G.run A κ (fun _ ↦ b) ω) ↔
      Accept κ true (D.run B κ (fun _ ↦ b) ω)) :
    G.ki μ A κ = D.ki μ B κ := by
  simp only [ki, outputProb, same]

theorem ki_bound {P : Suite} [DecidableEq U] {B C : Type*} [Nonempty B] [Nonempty C]
    {H : B → Bool → ℝ} {E : C → Bool → ℝ} {bs : Finset B} {cs : Finset C}
    (budget : G.Budget A c n) (sim : G.PathSimulations P μ A c H E bs cs) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.ki μ A k ≤ 2 * (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) :=
  counted_gap_bound budget sim

end Proofs.BeeKEM.Security.Game
