module

public import Proofs.BeeKEM.Security.WavePoolProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave

open MeasureTheory Batch.Pool Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N Q : Nat}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (D : Cells P W n h N Q) (S : Path.Sources P W) (p : Fin Q → Nat → Bool → ℝ)
    (step : ∀ i j, j < i → ∀ b,
      p i j.val b = (D i j b).prob S 0 true ∧ p i (j.val+1) b = (D i j b).prob S h true)
    (last : ∀ i b, p i i.val b = (D i i true).prob S 0 b)

include step last in
theorem signed :
    (∑ i, diff (p i 0)) = 2 * (Q : ℝ)^2 * h * (diff (testH D S) + diff (testE D S)) +
      Q * diff (testOut D S) := by
  refine assemble p (cell D (hRate S)) (cell D (eRate S))
    (fun i ↦ (D i i true).output S) ?_ ?_ ?_
  · intro i j lt
    rw [cell_before D _ lt, cell_before D _ lt, mul_add, pair_signed, pair_signed]
    obtain ⟨lt₁, rt₁⟩ := step i j lt true
    obtain ⟨lt₀, rt₀⟩ := step i j lt false
    rw [diff, diff, lt₁, rt₁, lt₀, rt₀]
    have e₁ := (D i j true).signedAt S true
    have e₀ := (D i j false).signedAt S true
    unfold hRate eRate
    unfold Pool.Delivery.testHAt Pool.Delivery.testEAt at e₁ e₀
    linear_combination e₁ - e₀
  · intro i
    have endEq : p i i.val = (D i i true).acceptance S :=
      funext fun b ↦ (last i b).trans ((D i i true).first_eq S b)
    rw [endEq, cell_last, cell_last]
    exact (D i i true).signed S
  · intro i j gt
    rw [cell_after D _ gt, cell_after D _ gt]
    simp [diff]

include step last in
theorem bound :
    |∑ i, diff (p i 0)| ≤ 2 * (Q : ℝ)^2 * h * (|diff (testH D S)| + |diff (testE D S)|) +
      Q * |diff (testOut D S)| := by
  rw [signed D S p step last]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (Q : ℝ), abs_of_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ)^2 * h),
    abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) le_rfl

end Proofs.BeeKEM.Security.Wave
