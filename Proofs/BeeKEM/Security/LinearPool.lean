module

public import Proofs.BeeKEM.Security.WavePoolFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Linear

open Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch

abbrev Cells (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Bool → Pool.Delivery P W n h N

abbrev Roots (P : Suite) (W : Type) (n h N Q : Nat) :=
  Fin Q → Pool.Delivery P W n h N

variable {P : Suite} {W α : Type} {n h N Q : Nat} (D : Cells P W n h N Q) (F : Roots P W n h N Q)

def route (f : Pool.Delivery P W n h N → Bool × Fin h → α) (j : Fin Q) (d : Bool × Fin h) : α :=
  f (D j d.1) (true, d.2)

def diagonal : Wave.Cells P W n h N Q := fun i _ _ ↦ F i

noncomputable def cell (f : Pool.Delivery P W n h N → Bool × Fin h → Bool → ℝ)
    (j : Fin Q) :=
  avg (route D f j) Prod.mk

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def testH := Wave.average (cell D (Wave.hRate S))
noncomputable def testE := Wave.average (cell D (Wave.eRate S))
noncomputable def testOut := Wave.average (fun i ↦ (F i).output S)

theorem hk_pair (j : Fin Q) :
    cell D (Wave.hRate S) j =
      Wave.pair h ((D j true).testHAt S true) ((D j false).testHAt S true) :=
  Wave.pair_eq (route D (Wave.hRate S) j)

theorem se_pair (j : Fin Q) :
    cell D (Wave.eRate S) j =
      Wave.pair h ((D j true).testEAt S true) ((D j false).testEAt S true) :=
  Wave.pair_eq (route D (Wave.eRate S) j)

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (p : Nat → Bool → ℝ)
    (step : ∀ j b, p j.val b = (D j b).prob S 0 true ∧
      p (j.val+1) b = (D j b).prob S h true)
    (last : diff (p Q) = ∑ i, diff ((F i).output S))

include step in
theorem signed_row (j : Fin Q) :
    diff (p j.val) - diff (p (j.val+1)) =
      2 * (h : ℝ) * (diff (cell D (Wave.hRate S) j) + diff (cell D (Wave.eRate S) j)) := by
  rw [hk_pair, se_pair, mul_add, Wave.pair_signed, Wave.pair_signed]
  obtain ⟨lt₁, rt₁⟩ := step j true
  obtain ⟨lt₀, rt₀⟩ := step j false
  rw [diff, diff, lt₁, rt₁, lt₀, rt₀]
  linear_combination (D j true).signedAt S true - (D j false).signedAt S true

include step in
theorem signed_prefix :
    diff (p 0) - diff (p Q) =
      2 * (Q : ℝ) * h * (diff (testH D S) + diff (testE D S)) := by
  rw [← Finset.sum_range_sub' (fun k ↦ diff (p k)) Q, ← Fin.sum_univ_eq_sum_range]
  simp only [signed_row D S p step, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Wave.average_signed, testH, testE]
  ring

include step last in
theorem signed :
    diff (p 0) = 2 * (Q : ℝ) * h * (diff (testH D S) + diff (testE D S)) +
      Q * diff (testOut F S) := by
  rw [← signed_prefix D S p step, testOut, Wave.average_signed, ← last, sub_add_cancel]

include step last in
theorem bound :
    |diff (p 0)| ≤ 2 * (Q : ℝ) * h * (|diff (testH D S)| + |diff (testE D S)|) +
      Q * |diff (testOut F S)| := by
  rw [signed D F S p step last]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (Q : ℝ), abs_of_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ) * h),
    abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) le_rfl

end Proofs.BeeKEM.Security.Linear
