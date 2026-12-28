module

public import Proofs.BeeKEM.Security.PhaseIntegral
public import Proofs.BeeKEM.Security.CommonSampleMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Batch.Path Wide.Select
open Wide.Select.Lottery.Retry (mean)

variable {α W : Type} {u L Q h N M B : Nat}

def collect (D : Fin u → Fin (L*Q) → α) (j : Fin ((u*L)*Q)) : α :=
  AllowedTargets.combine D (j.cast (Nat.mul_assoc u L Q))

theorem collect_apply (D : Fin u → Fin (L*Q) → α) (j : Fin ((u*L)*Q)) :
    ∃ i t, collect D j = D i t :=
  ⟨_,_,rfl⟩

variable [MeasurableSpace W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P W)

noncomputable def rawDelta (D : Raw.Cells P W n h N Q) :=
  diff (Raw.testH D S) + diff (Raw.testE D S) + diff (Raw.testOut D S)

noncomputable def flexDelta (D : Flex.Cells P W n h N Q) :=
  diff (Flex.testH D S) + diff (Flex.testE D S)

theorem cast_mean {U : Nat} (X : Type) (rate : ∀ d, (Fin d → X) → ℝ)
    (a : Fin U → X) (eq : Q = U) :
    rate Q (fun j ↦ a (j.cast eq)) = rate U a := by
  subst Q
  rfl

theorem raw_collect (D : Fin u → Raw.Cells P W n h N (L*Q)) :
    rawDelta S (collect D) = rawDelta S (AllowedTargets.combine D) :=
  cast_mean _ (fun _ ↦ rawDelta S) (AllowedTargets.combine D) (Nat.mul_assoc u L Q)

theorem flex_collect (D : Fin u → Flex.Cells P W n h N (L*Q)) :
    flexDelta S (collect D) = flexDelta S (AllowedTargets.combine D) :=
  cast_mean _ (fun _ ↦ flexDelta S) (AllowedTargets.combine D) (Nat.mul_assoc u L Q)

theorem distribute (f g : Fin u → ℝ) (T : ℝ) (positive : 0 < M) (size : L = M * B)
    (total : mean (fun i ↦ (M : ℝ) * (f i - g i)) =
      2 * ((L*Q : Nat) : ℝ) * h * T) :
    mean f = mean g + 2 * (B : ℝ) * Q * h * T := by
  apply Common.divide positive size
  rw [mean, mean, ← sub_div, ← mul_div_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simpa only [mean,Nat.cast_mul,← mul_assoc] using total

variable (positive : 0 < M) (size : L = M * B) (hu : 0 < u)
include positive size hu

theorem raw_average (D : Fin u → Raw.Cells P W n h N (L*Q)) (f g : Fin u → ℝ)
    (law : ∀ i, f i = g i + 2 * (B : ℝ) * Q * h * rawDelta S (D i)) :
    mean f = mean g + 2 * (B : ℝ) * Q * h * rawDelta S (collect D) := by
  rw [raw_collect]
  apply distribute f g _ positive size
  apply Common.Sample.raw_mean S hu D
  intro i
  rw [law, add_sub_cancel_left,Nat.cast_mul,congrArg (Nat.cast : Nat → ℝ) size,Nat.cast_mul]
  unfold rawDelta
  ring

theorem flex_average (D : Fin u → Flex.Cells P W n h N (L*Q)) (f g : Fin u → ℝ)
    (law : ∀ i, f i = g i + 2 * (B : ℝ) * Q * h * flexDelta S (D i)) :
    mean f = mean g + 2 * (B : ℝ) * Q * h * flexDelta S (collect D) := by
  rw [flex_collect]
  apply distribute f g _ positive size
  apply Common.Sample.flex_mean S hu D
  intro i
  rw [law,add_sub_cancel_left,Nat.cast_mul,congrArg (Nat.cast : Nat → ℝ) size,Nat.cast_mul]
  unfold flexDelta
  ring

end Proofs.BeeKEM.Security.Live.Phase
