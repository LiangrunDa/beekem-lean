module

public import Proofs.BeeKEM.Security.PathOutput
public import Proofs.BeeKEM.Security.PathAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Delivery

open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {h n : Nat}

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (D : Delivery P W n h) (width : Fin h → Nat) (S : Sources P W)

def hkrTests (b : Bool) (i : Fin h) := (D.context width b i).nike true

def cpaTests (b : Bool) (i : Fin h) := (D.context width b i).se

noncomputable def testH := avg (hkr (S.tapes n width)) (D.hkrTests width)

noncomputable def testE := avg (cpa (S.tapes n width)) (D.cpaTests width)

noncomputable def expense : ℝ :=
  2 * (h : ℝ) * (|diff (D.testH width S)| + |diff (D.testE width S)|) + D.outputGap width S

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem signed :
    diff (D.prob width S 0) =
      2 * (h : ℝ) * (diff (D.testH width S) + diff (D.testE width S)) +
        diff (D.output width S) := by
  have e := telescope (hkr (S.tapes n width)) (cpa (S.tapes n width))
    (D.hkrTests width) (D.cpaTests width) (D.prob width S) (D.signed_step width S)
  rw [show D.prob width S h = D.output width S from funext (D.last width S)] at e
  exact e

theorem bound :
    |D.prob width S 0 true - D.prob width S 0 false| ≤ D.expense width S := by
  change |diff (D.prob width S 0)| ≤ _
  rw [signed]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (h : ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) le_rfl

theorem testH_run (b : Bool) :
    ((Averaging.draw 1 h).prod (Measure.infinitePi (S.tapes n width))).real
      {r | Averaging.run 1 h (fun _ ↦ h) (plan (D.hkrTests width)) HKR.lift b r = true} =
      D.testH width S b :=
  hkr_run_law_discrete _ _ _ _ _ _

theorem testE_run (b : Bool) :
    ((Averaging.draw 1 h).prod (Measure.infinitePi (S.tapes n width))).real
      {r | Averaging.run 1 h (fun _ ↦ h) (plan (D.cpaTests width)) CPA.lift b r = true} =
      D.testE width S b :=
  cpa_run_law_discrete _ _ _ _ _ _

end Proofs.BeeKEM.Security.Batch.Path.Delivery
