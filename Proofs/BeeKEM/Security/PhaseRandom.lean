module

public import Proofs.BeeKEM.Security.PhaseJoin
public import Proofs.BeeKEM.Security.RetryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Wide Wide.Select Wide.Select.Common Batch.Path
open Wide.Select.Lottery.Retry (mean)
variable {u Q h N m q L : Nat}

variable {W : Type} [MeasurableSpace W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {B M : Nat} {a : ℝ}
variable (S : Sources P W) (hu : 0 < u) (pos : 0 < M) (size : L = M * B)
include hu pos size

theorem random_raw (D : Fin u → Bool → Raw.Cells P W n h N (L*Q)) (r m : Fin u → ℝ)
    (each : ∀ i, Bounds a (2 * (B : ℝ) * Q * h * rawDelta S (D i false))
      (2 * (B : ℝ) * Q * h * rawDelta S (D i true)) (r i) (m i)) :
    Bounds a
      (2 * (B : ℝ) * Q * h * rawDelta S (collect fun i ↦ D i false))
      (2 * (B : ℝ) * Q * h * rawDelta S (collect fun i ↦ D i true))
      (mean r) (mean m) := by
  have test (b : Bool) := raw_average S pos size
    hu (fun i ↦ D i b) (fun i ↦ 2 * (B : ℝ) * Q * h * rawDelta S (D i b))
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  rw [← test false, ← test true]
  have e := Bounds.average (a := fun _ ↦ a) each
  rwa [Lottery.Retry.mean_const hu] at e

theorem random_flex (D : Fin u → Bool → Flex.Cells P W n h N (L*Q)) (r m : Fin u → ℝ)
    (each : ∀ i, Bounds a (2 * (B : ℝ) * Q * h * flexDelta S (D i false))
      (2 * (B : ℝ) * Q * h * flexDelta S (D i true)) (r i) (m i)) :
    Bounds a
      (2 * (B : ℝ) * Q * h * flexDelta S (collect fun i ↦ D i false))
      (2 * (B : ℝ) * Q * h * flexDelta S (collect fun i ↦ D i true))
      (mean r) (mean m) := by
  have test (b : Bool) := flex_average S pos size
    hu (fun i ↦ D i b) (fun i ↦ 2 * (B : ℝ) * Q * h * flexDelta S (D i b))
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  rw [← test false, ← test true]
  have e := Bounds.average (a := fun _ ↦ a) each
  rwa [Lottery.Retry.mean_const hu] at e
end Proofs.BeeKEM.Security.Live.Phase
