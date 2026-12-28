module

public import Proofs.BeeKEM.Security.WaveAverage
public import Proofs.BeeKEM.Security.PoolBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool.Delivery

open MeasureTheory Batch.Path

variable {P : Suite} {W : Type} {n h N : Nat} (D : Delivery P W n h N)

def runHAt (b : Bool) := Wave.select (fun i ↦ D.hkrAt (b, i))
def runEAt (b : Bool) := Wave.select (fun i ↦ D.cpaAt (b, i))

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def testHAt (b : Bool) :=
  Wave.average (fun i ↦ hkr (tapes S n h N) ((D.context b i).nike true))

noncomputable def testEAt (b : Bool) :=
  Wave.average (fun i ↦ cpa (tapes S n h N) (D.context b i).se)

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem testHAt_law (b w : Bool) :
    ((Position.draw h).prod (tapes S n h N N)).real {x | D.runHAt b w x = true} =
      D.testHAt S b w :=
  Wave.select_law _ (fun i ↦ D.hkrAt (b, i))
    (fun i ↦ hkr (tapes S n h N) ((D.context b i).nike true))
    (fun _ _ ↦ measurable_of_countable _) (fun _ _ ↦ rfl) w

theorem testEAt_law (b w : Bool) :
    ((Position.draw h).prod (tapes S n h N N)).real {x | D.runEAt b w x = true} =
      D.testEAt S b w :=
  Wave.select_law _ (fun i ↦ D.cpaAt (b, i))
    (fun i ↦ cpa (tapes S n h N) (D.context b i).se)
    (fun _ _ ↦ measurable_of_countable _) (fun _ _ ↦ rfl) w

theorem signedAt (b : Bool) :
    D.prob S 0 b - D.prob S h b =
      (h : ℝ) * (diff (D.testHAt S b) + diff (D.testEAt S b)) :=
  Wave.telescope (fun k ↦ D.prob S k b)
    (fun i ↦ hkr (tapes S n h N) ((D.context b i).nike true))
    (fun i ↦ cpa (tapes S n h N) (D.context b i).se) (D.signed_step S b)

theorem boundAt (b : Bool) :
    |D.prob S 0 b - D.prob S h b| ≤
      (h : ℝ) * (|diff (D.testHAt S b)| + |diff (D.testEAt S b)|) := by
  rw [D.signedAt S b, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Proofs.BeeKEM.Security.Batch.Pool.Delivery
