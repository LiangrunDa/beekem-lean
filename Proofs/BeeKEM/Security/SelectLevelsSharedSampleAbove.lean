module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleRelative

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

variable {W : Concentration.Weights X} {hit : I → X → Prop} {z a b : Nat}

def Above (z a : Nat) (w : ℝ≥0∞) := 2 ≤ z ∧ 1 ≤ (z : ℝ≥0∞)^a * w

theorem relative_le {v w : ℝ≥0∞} (big : Above z a w)
    (low : (z : ℝ≥0∞)^(a+b+2) * v ≤ 1) :
    4 * (z : ℝ≥0∞)^b * v ≤ w := by
  obtain ⟨large,ok⟩ := big
  have pos : 0 < (z : ℝ≥0∞) := by exact_mod_cast (by omega : 0 < z)
  have four : (4 : ℝ≥0∞) ≤ (z : ℝ≥0∞)^2 := by
    have le : (2 : ℝ≥0∞) ≤ (z : ℝ≥0∞) := by exact_mod_cast large
    exact (by norm_num : (4 : ℝ≥0∞) ≤ 2^2).trans (pow_le_pow_left le 2)
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero a pos.ne') (by finiteness)).mp
  refine le_trans ?_ (low.trans ok)
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_right_comm (z ^ a : ℝ≥0∞) 4]
  exact mul_le_mul_left (mul_le_mul_right four _) _

theorem relative_of_above (big : Above z a (W.value p))
    (low : ∀ i, (z : ℝ≥0∞)^(a+b+2) * W.value (fun t ↦ p t ∧ hit i t) ≤ 1) :
    Relative W p hit z a b :=
  .inr ⟨big.1,big.2,fun i ↦ relative_le big (low i)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedSample
