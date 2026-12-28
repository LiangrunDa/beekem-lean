module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Empirical (either measurable_either either_le)
open Concentration (both)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N : Nat}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hit : I → X → Prop} {z a b : Nat}

def Separated (μ : Measure Ω) (v : Bool → Ω → X) (n : Nat) (p : X → Prop)
    (hit : I → X → Prop) (N z a b : Nat) : Prop :=
  Rare μ v n p hit N ((z : ℝ≥0∞)^b) ∧
    (μ (either v n p) = 0 ∨ 2 ≤ z ∧ 1 ≤ 2 * (z : ℝ≥0∞)^a * μ (either v n p))

def Relative (W : Concentration.Weights X) (p : X → Prop)
    (hit : I → X → Prop) (z a b : Nat) : Prop :=
  W.value p = 0 ∨ 2 ≤ z ∧ 1 ≤ (z : ℝ≥0∞)^a * W.value p ∧
    ∀ i, 4 * (z : ℝ≥0∞)^b * W.value (fun t ↦ p t ∧ hit i t) ≤ W.value p

variable (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})

theorem separated_of_relative [Fintype I] (size : Fintype.card I ≤ 2^N) (pos : 0 < N)
    (yes : Relative (both μ v meas n) p hit z a b) :
    Separated μ v n p hit N z a b := by
  obtain ⟨lo,hi⟩ := either_le (μ := μ) meas n p
  rcases yes with empty|⟨large,good,small⟩
  · have none := nonpos_iff_eq_zero.mp (lo.trans_eq empty)
    exact ⟨rare_of_empty none pos,.inl none⟩
  constructor
  · apply rare_of_weight meas size
    intro i
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top).mp
    rw [← mul_assoc,← mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]
    exact (small i).trans hi
  right
  refine ⟨large,good.trans ?_⟩
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_right hi _

theorem Separated.bounds (yes : Separated μ v n p hit N z a b) (pos : 0 < N) :
    ((both μ v meas n).value p = 0 ∨ 2 ≤ z ∧
      1 ≤ 2 * (z : ℝ≥0∞)^a * (both μ v meas n).value p) ∧
    ∀ i, (z : ℝ≥0∞)^b * (both μ v meas n).value (fun t ↦ p t ∧ hit i t) ≤
      2 * (both μ v meas n).value p := by
  obtain ⟨lo,hi⟩ := either_le (μ := μ) meas n p
  constructor
  · rcases yes.2 with off|⟨large,good⟩
    · rw [off,mul_zero] at hi
      exact .inl (nonpos_iff_eq_zero.mp hi)
    exact .inr ⟨large,good.trans (mul_le_mul_right lo _)⟩
  exact fun i ↦ (yes.1.weight meas pos i).trans (mul_le_mul_right lo _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
