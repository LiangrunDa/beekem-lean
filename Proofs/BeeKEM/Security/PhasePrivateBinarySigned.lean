module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory
open scoped ENNReal

variable {U Ω S R : Type} [MeasurableSpace Ω]
    (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (k : Nat)

noncomputable def adjustedGap : ℝ := G.falseGap μ A k + (1-G.safeProb μ A k true)

variable {G μ A k}

theorem adjusted_identity [IsFiniteMeasure μ]
    (meas : ∀ b, MeasurableSet {ω | Accept k b (G.run A k (fun _ ↦ b) ω)}) :
    2*(G.advantage μ A k - 1/2) = -G.adjustedGap μ A k +
      G.extraWin μ A k true + G.extraWin μ A k false := by
  rw [adjustedGap,false_identity meas]
  ring

theorem adjusted_necessary [IsFiniteMeasure μ]
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ true) ω)}) :
    ENNReal.ofReal (-G.adjustedGap μ A k) ≤ ENNReal.ofReal (G.advantage μ A k - 1/2) +
      ENNReal.ofReal (G.advantage μ A k - 1/2) := by
  have hit (b : Bool) : G.outputProb μ A k b (fun _ ↦ b) ≤ G.success μ A k b :=
    measureReal_mono fun _ h ↦ ⟨h.1,.inr h.2⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [adjustedGap,safeProb_eq true true meas,advantage,falseGap]
  linarith only [hit true,hit false]

theorem adjusted_excess [IsProbabilityMeasure μ]
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ true) ω)}) :
    G.advantage μ A k - 1/2 ≤ -G.adjustedGap μ A k / 2 +
      (G.automatic μ A k true + G.automatic μ A k false) / 2 := by
  rw [adjustedGap,safeProb_eq true true meas,advantage,falseGap]
  linarith only [score_le (G := G) (μ := μ) (A := A) (κ := k) true,
    score_le (G := G) (μ := μ) (A := A) (κ := k) false]

theorem adjusted_bound [IsProbabilityMeasure μ] {bad : (Nat → Bool) → Set Ω} {ε : ℝ≥0∞}
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ true) ω)})
    (joint : ∀ w, μ {ω | ω ∈ bad w ∨ (G.run A k w ω).autoWin = true} ≤ ε) :
    ENNReal.ofReal (G.advantage μ A k - 1/2) ≤ ENNReal.ofReal (-G.adjustedGap μ A k) / 2 + ε := by
  have auto (b : Bool) : ENNReal.ofReal (G.automatic μ A k b) ≤ ε := by
    rw [automatic,ofReal_measureReal]
    exact le_trans (measure_mono fun _ h ↦ Or.inr h.2) (joint (fun _ ↦ b))
  apply (ENNReal.ofReal_le_ofReal (G.adjusted_excess (μ := μ) meas)).trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_div_of_pos zero_lt_two,ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  refine add_le_add le_rfl ?_
  apply (ENNReal.div_le_div_right (ENNReal.ofReal_add_le.trans
    (add_le_add (auto true) (auto false))) _).trans
  rw [ENNReal.add_div,ENNReal.add_halves]

end Proofs.BeeKEM.Security.Game
