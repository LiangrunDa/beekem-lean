module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Concentration Registration
open Replay.Mixed (Seed encode)

variable {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Bool → Ω → X} {p : X → Prop} {k B L : Nat}

def either (v : Bool → Ω → X) (n : Nat) (p : X → Prop) :=
  {w | n ≠ 0 ∧ ∃ b, p (v b w)}

theorem measurable_either (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (n : Nat) (p : X → Prop) : MeasurableSet (either v n p) := by
  by_cases zero : n = 0
  · simp [either,zero]
  have eq : either v n p = {w | p (v true w)} ∪ {w | p (v false w)} := by
    ext w
    simp [either,zero,or_comm]
  rw [eq]
  exact (meas _ _).union (meas _ _)

theorem either_le (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (n : Nat) (p : X → Prop) :
    μ (either v n p) ≤ (both μ v meas n).value p ∧
      (both μ v meas n).value p ≤ 2 * μ (either v n p) := by
  by_cases zero : n = 0
  · simp [either,zero,both,pair,active]
  simp only [both,pair,active,ite_eq_right zero,two_mul]
  have eq : either v n p = {w | p (v true w)} ∪ {w | p (v false w)} := by
    ext w
    simp [either,zero,or_comm]
  rw [eq]
  exact ⟨measure_union_le _ _,add_le_add (measure_mono Set.subset_union_left)
    (measure_mono Set.subset_union_right)⟩

theorem real_small (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (small : (32:ℝ≥0∞) * B * (both μ v meas n).value p ≤ 1) :
    (16 : ℝ) * (2*B : Nat) * μ.real (either v n p) ≤ 1 := by
  have le := (mul_le_mul' le_rfl (either_le (μ := μ) meas n p).1).trans small
  have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) le
  rw [measureReal_def]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one,ENNReal.toReal_ofNat] at h
  push_cast
  linarith

theorem real_large (meas : ∀ b (p : X → Prop), MeasurableSet {w | p (v b w)})
    (low : ((2*B : Nat) : ℝ) * μ.real (either v n p) < 1) :
    (B : ℝ≥0∞) * (both μ v meas n).value p ≤ 1 := by
  apply le_trans (mul_le_mul' le_rfl (either_le (μ := μ) meas n p).2)
  have le := ENNReal.ofReal_le_ofReal low.le
  rw [ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one,
    ENNReal.ofReal_natCast,Nat.cast_mul,Nat.cast_ofNat] at le
  rw [← mul_assoc,mul_comm (B : ℝ≥0∞)]
  exact le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
