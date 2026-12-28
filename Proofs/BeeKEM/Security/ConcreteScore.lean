module

public import Proofs.BeeKEM.Security.ScoreIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory
open scoped ENNReal

variable {U Ω S R : Type} [MeasurableSpace Ω]

structure Guarantee (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (k : Nat)
    (bad : (Nat → Bool) → Set Ω) (d : ℝ) (ε : ℝ≥0∞) : Prop where
  confidentiality : G.ki μ A k ≤ d
  reliability : ∀ w, μ {ω | ω ∈ bad w ∨ (G.run A k w ω).autoWin = true} ≤ ε
  score : ENNReal.ofReal (G.advantage μ A k - 1/2) ≤ ENNReal.ofReal d / 2 + ε

variable {G : Game U Ω S R} {μ : Measure Ω} {A : Player U R} {k : Nat}
    {bad : (Nat → Bool) → Set Ω} {d : ℝ} {ε : ℝ≥0∞}

theorem guarantee [IsProbabilityMeasure μ]
    (meas : MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)})
    (ki : G.ki μ A k ≤ d)
    (joint : ∀ w, μ {ω | ω ∈ bad w ∨ (G.run A k w ω).autoWin = true} ≤ ε) :
    G.Guarantee μ A k bad d ε := by
  refine ⟨ki, joint, ?_⟩
  have auto (b : Bool) : ENNReal.ofReal (G.automatic μ A k b) ≤ ε := by
    rw [automatic, ofReal_measureReal]
    exact le_trans (measure_mono fun _ h ↦ Or.inr h.2) (joint (fun _ ↦ b))
  have le := G.score_le_ki (μ := μ) meas
  rw [add_assoc] at le
  apply (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr le)).trans
  apply ENNReal.ofReal_add_le.trans
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  refine add_le_add (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ki) _) ?_
  apply (ENNReal.div_le_div_right (ENNReal.ofReal_add_le.trans
    (add_le_add (auto true) (auto false))) _).trans
  rw [ENNReal.add_div, ENNReal.add_halves]

end Proofs.BeeKEM.Security.Game
