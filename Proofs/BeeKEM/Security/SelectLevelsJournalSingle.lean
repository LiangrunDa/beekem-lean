module

public import Proofs.BeeKEM.Security.SelectLevelsJournalLate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Empirical (either)
open Concentration (both)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {N M L z a b r : Nat}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hit : I → X → Prop}
    (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

theorem Separated.single_le (yes : Separated μ v n p hit N z a b)
    (pos : 0 < N) (le : r+1 ≤ b) (i : I) :
    (z : ℝ≥0∞)^r * (both μ v meas n).value (fun t ↦ p t ∧ hit i t) ≤ 1 := by
  have bound := yes.1.weight meas pos i
  rcases yes.2 with empty|⟨high,_⟩
  · have zero := nonpos_iff_eq_zero.mp ((Empirical.either_le (μ := μ) meas n p).2.trans_eq
      (by rw [empty,mul_zero]))
    have off := nonpos_iff_eq_zero.mp
      (((both μ v meas n).mono (p := fun t ↦ p t ∧ hit i t) fun _ h ↦ h.1).trans_eq zero)
    rw [off,mul_zero]
    exact bot_le
  have two : (2 : ℝ≥0∞) ≤ z := by exact_mod_cast high
  have one : (1 : ℝ≥0∞) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have power : 2 * (z : ℝ≥0∞)^r ≤ (z : ℝ≥0∞)^b := by
    refine (mul_le_mul_left two _).trans ?_
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ one le
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top).mp
  rw [← mul_assoc]
  exact (mul_le_mul_left power _).trans
    (bound.trans (mul_le_mul_right (prob_le_one) _))

theorem lengths_single (yes : Holdout.Lengths μ v n p hit M L z a ((b+2)*2))
    (pos : 0 < M) (le : r ≤ 2*b+3) (i : I) :
    (z : ℝ≥0∞)^r * (both μ v meas n).value (fun t ↦ p t ∧ hit i t) ≤ 1 :=
  (yes M ((b+2)*2) ⟨pos,.inl ⟨le_rfl,le_rfl⟩⟩).single_le meas pos (by omega) i

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
