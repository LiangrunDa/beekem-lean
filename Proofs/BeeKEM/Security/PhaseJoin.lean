module

public import Proofs.BeeKEM.Security.PhaseBalance
public import Proofs.BeeKEM.Security.PhaseAutoPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Wide Wide.Select Wide.Select.Common Batch.Path
open Wide.Select.Lottery.Retry (mean)
variable {u Q h N m q L : Nat}

theorem mean_zero (u : Nat) : mean (fun _ : Fin u ↦ (0 : ℝ)) = 0 := by
  simp [mean]

variable {W : Type} [MeasurableSpace W]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

section Combine

variable (S : Sources P W) (hu : 0 < u)

include hu

theorem merge_raw (D : Fin u → Bool → Raw.Cells P W n h N (L*Q)) (a r m : Fin u → ℝ)
    (each : ∀ i, Bounds (a i) (2 * (L : ℝ) * Q * h * rawDelta S (D i false))
      (2 * (L : ℝ) * Q * h * rawDelta S (D i true)) (r i) (m i)) :
    Bounds (mean a)
      (2 * (L : ℝ) * Q * h * rawDelta S (collect fun i ↦ D i false))
      (2 * (L : ℝ) * Q * h * rawDelta S (collect fun i ↦ D i true))
      (mean r) (mean m) := by
  have test (b : Bool) := raw_average S (B := L) (by decide : 0 < 1) (one_mul L).symm
    hu (fun i ↦ D i b) (fun i ↦ 2 * (L : ℝ) * Q * h * rawDelta S (D i b))
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  rw [← test false, ← test true]
  exact Bounds.average each

theorem merge_flex (D : Fin u → Bool → Flex.Cells P W n h N (L*Q)) (a r m : Fin u → ℝ)
    (each : ∀ i, Bounds (a i) (2 * (L : ℝ) * Q * h * flexDelta S (D i false))
      (2 * (L : ℝ) * Q * h * flexDelta S (D i true)) (r i) (m i)) :
    Bounds (mean a)
      (2 * (L : ℝ) * Q * h * flexDelta S (collect fun i ↦ D i false))
      (2 * (L : ℝ) * Q * h * flexDelta S (collect fun i ↦ D i true))
      (mean r) (mean m) := by
  have test (b : Bool) := flex_average S (B := L) (by decide : 0 < 1) (one_mul L).symm
    hu (fun i ↦ D i b) (fun i ↦ 2 * (L : ℝ) * Q * h * flexDelta S (D i b))
    (fun _ ↦ 0) (fun _ ↦ (zero_add _).symm)
  simp only [mean_zero,zero_add] at test
  rw [← test false, ← test true]
  exact Bounds.average each

end Combine

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (J : Partition (q+1) N) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (k : Nat)

theorem raw_rate {A : Wide.Player P n m} (limit : Game.QueryBound A (q+1)) :
    diff (Plain.rate (q := q) hh K e S A k) / (N : ℝ) =
      mean (fun d ↦ diff (Plain.rate (q := q) hh K e S (stage J k d A) k)) := by
  have eq := signed (generate m q h hh K e) Data.unchanged (fun _ ↦ A) k J
    (draws S m q h) (fun _ ↦ limit)
  rw [div_eq_iff (Nat.cast_ne_zero.mpr J.positive.ne'),mul_comm]
  simpa only [diff,score, Data.derivedEvent, Data.original, Plain.rate, Game.outputProb] using! eq

theorem flex_rate {A : Derived.Tagged P n m q} (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (Derived.rate hh K e enc decode S A k) / (N : ℝ) =
      mean (fun d ↦ diff (Derived.rate hh K e enc decode S
        (fun t ↦ stage J k d (A t)) k)) := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr J.positive.ne'),mul_comm]
  exact signed (generate m q h hh K e) (Derived.transform enc decode)
    (fun x ↦ A (Derived.tags x)) k J (draws S m q h) (fun _ ↦ limit _)

end Proofs.BeeKEM.Security.Live.Phase
