module

public import Proofs.BeeKEM.Security.ScoreIdentity
public import Proofs.BeeKEM.Security.ConcreteScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory
open scoped ENNReal

variable {U Ω S R : Type} [MeasurableSpace Ω]
    (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (k : Nat)

noncomputable def falseGap : ℝ :=
  G.outputProb μ A k false (fun _ ↦ true) - G.outputProb μ A k false (fun _ ↦ false)

variable {G μ A k}

theorem false_identity [IsFiniteMeasure μ]
    (meas : ∀ b, MeasurableSet {ω | Accept k b (G.run A k (fun _ ↦ b) ω)}) :
    G.advantage μ A k =
      (G.safeProb μ A k true - G.falseGap μ A k +
        G.extraWin μ A k true + G.extraWin μ A k false) / 2 := by
  rw [advantage,success_eq true (meas true),success_eq false (meas false),
    safeProb_eq true true (meas true),falseGap]
  ring

theorem false_excess [IsProbabilityMeasure μ]
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ true) ω)}) :
    G.advantage μ A k - 1/2 ≤ -G.falseGap μ A k / 2 +
      (G.automatic μ A k true + G.automatic μ A k false) / 2 := by
  have h : G.safeProb μ A k true ≤ 1 := by
    unfold safeProb
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  rw [safeProb_eq true true meas] at h
  rw [advantage,falseGap]
  linarith only [h,score_le (G := G) (μ := μ) (A := A) (κ := k) true,
    score_le (G := G) (μ := μ) (A := A) (κ := k) false]

theorem false_bound [IsProbabilityMeasure μ] {bad : (Nat → Bool) → Set Ω} {ε : ℝ≥0∞}
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ true) ω)})
    (joint : ∀ w, μ {ω | ω ∈ bad w ∨ (G.run A k w ω).autoWin = true} ≤ ε) :
    ENNReal.ofReal (G.advantage μ A k - 1/2) ≤ ENNReal.ofReal (-G.falseGap μ A k) / 2 + ε := by
  have auto (b : Bool) : ENNReal.ofReal (G.automatic μ A k b) ≤ ε := by
    rw [automatic,ofReal_measureReal]
    exact le_trans (measure_mono fun _ h ↦ Or.inr h.2) (joint (fun _ ↦ b))
  apply (ENNReal.ofReal_le_ofReal (G.false_excess (μ := μ) meas)).trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_div_of_pos zero_lt_two,ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  refine add_le_add le_rfl ?_
  apply (ENNReal.div_le_div_right (ENNReal.ofReal_add_le.trans
    (add_le_add (auto true) (auto false))) _).trans
  rw [ENNReal.add_div,ENNReal.add_halves]

end Proofs.BeeKEM.Security.Game
