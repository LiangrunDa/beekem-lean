module

public import Proofs.BeeKEM.Security.Export

@[expose] public section

namespace Proofs.BeeKEM.Security.Export

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N Q : Nat}
    (D : Linear.Cells P W n h N Q) (F : Linear.Roots P W n h N Q)

def runOut (enc : P.DK → Bits n) :=
  Wave.select (fun i b (t : Batch.Tape P (Pool.Sim P W h N) 1) ↦ (test (F i) enc).run b t)

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)
    (enc : P.DK → Bits n)

noncomputable def testOut :=
  Wave.average (fun i ↦ hkr (tapes S h N) (test (F i) enc))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem testOut_law (b : Bool) :
    ((Position.draw Q).prod (tapes S h N 1)).real {x | runOut F enc b x = true} =
      testOut F S enc b :=
  Wave.select_law _ (fun i w (t : Batch.Tape P (Pool.Sim P W h N) 1) ↦ (test (F i) enc).run w t)
    (fun i ↦ hkr (tapes S h N) (test (F i) enc))
    (fun _ _ ↦ measurable_of_countable _) (fun _ _ ↦ rfl) b

variable (p : Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (law : MeasurePreserving enc S.keys (uniform n))
    (step : ∀ j b, p j.val b = (D j b).prob S 0 true ∧
      p (j.val+1) b = (D j b).prob S h true)
    (last : diff (p Q) = ∑ i, diff (derivedProb (F i) S enc))

include root law in
theorem terminal_sum :
    (∑ i, diff (derivedProb (F i) S enc)) = Q * diff (testOut F S enc) := by
  rw [testOut, Wave.average_signed]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg diff
    (funext (derivedProb_eq (F i) S enc root law))

include root law step last in
theorem signed :
    diff (p 0) = 2 * (Q : ℝ) * h * (diff (Linear.testH D S) + diff (Linear.testE D S)) +
      Q * diff (testOut F S enc) := by
  rw [← Linear.signed_prefix D S p step, ← terminal_sum F S enc root law, ← last, sub_add_cancel]

include root law step last in
theorem bound :
    |diff (p 0)| ≤ 2 * (Q : ℝ) * h * (|diff (Linear.testH D S)| + |diff (Linear.testE D S)|) +
      Q * |diff (testOut F S enc)| := by
  rw [signed D F S enc p root law step last]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (Q : ℝ), abs_of_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ) * h),
    abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) le_rfl

end Proofs.BeeKEM.Security.Export
