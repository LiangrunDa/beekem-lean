module

public import Proofs.BeeKEM.Security.CommonCostDraw
public import Proofs.BeeKEM.Security.CommonMassConcrete
public import Proofs.BeeKEM.Security.RetryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

theorem mean_sub (hu : 0 < u) (x : ℝ) (g : Fin u → ℝ) :
    mean (fun s ↦ x - g s) = x - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]
  exact congrArg (· - mean g) (Lottery.Retry.mean_const hu x)

theorem mean_le {f g : Fin u → ℝ} (le : ∀ s, f s ≤ g s) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ le s) (by positivity)

theorem mean_add (f g : Fin u → ℝ) :
    mean (fun s ↦ f s + g s) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem cancel {Q : Nat} {x : ℝ} (hu : 0 < u) (f : Fin u → ℝ)
    (eq : 2 * (u : ℝ) * Q * h * x = ∑ i, f i) :
    mean f = 2 * (Q : ℝ) * h * x := by
  rw [mean, div_eq_iff (by positivity : (u : ℝ) ≠ 0), ← eq]
  ring

variable {N Q : Nat} {W : Type} [MeasurableSpace W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P W) (hu : 0 < u)

include hu

theorem raw_mean (D : Fin u → Raw.Cells P W n h N Q)
    (g : Fin u → ℝ) (eq : ∀ i, g i = 2 * (Q : ℝ) * h *
      (diff (Raw.testH (D i) S) + diff (Raw.testE (D i) S) + diff (Raw.testOut (D i) S))) :
    mean g = 2 * (Q : ℝ) * h * (diff (Raw.testH (combine D) S) +
      diff (Raw.testE (combine D) S) + diff (Raw.testOut (combine D) S)) := by
  apply cancel hu
  rw [mul_add, mul_add, Raw.testH, Raw.testE, Raw.testOut, Raw.nike, Raw.se, Raw.output,
    AllowedTargets.rate, AllowedTargets.rate, AllowedTargets.rate,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← mul_add, eq i]
  rfl

theorem flex_mean (D : Fin u → Flex.Cells P W n h N Q)
    (g : Fin u → ℝ) (eq : ∀ i, g i = 2 * (Q : ℝ) * h *
      (diff (Flex.testH (D i) S) + diff (Flex.testE (D i) S))) :
    mean g = 2 * (Q : ℝ) * h *
      (diff (Flex.testH (combine D) S) + diff (Flex.testE (combine D) S)) := by
  apply cancel hu
  rw [mul_add, Flex.testH, Flex.testE, Flex.nike, Flex.se,
    derived_rate, derived_rate, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, eq i]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
