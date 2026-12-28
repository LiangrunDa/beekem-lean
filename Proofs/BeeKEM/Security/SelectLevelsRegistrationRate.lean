module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Oracle Oracle.Paper
open Oracle.RandomBits (Program)

variable {P : Suite} {n r : Nat}

variable (bit : P.DK → Bool) (fee : Nat)

theorem ideal_set :
    {x | result (test bit fee) hkAnswer false x = true} =
      Set.univ ×ˢ ({p : Fin 3 → Batch.Pair P | (p 1).1 = (p 2).1} ×ˢ
        {k : Fin 2 → P.DK | bit (k 0) ≠ bit (k 1)}) := by
  ext x
  simp only [Set.mem_ofPred_eq,ideal,Set.mem_prod,Set.mem_univ,true_and]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [MeasurableSingletonClass P.PK]
    (S : Sources P Unit)

theorem same_rate :
    (Measure.pi fun _ : Fin 3 ↦ S.pairs).real {p | (p 1).1 = (p 2).1} =
      (Groups.coincidence S).toReal :=
  congrArg ENNReal.toReal ((lastTwo S.pairs).measure_preimage
    (Groups.same_measurable (P := P)).nullMeasurableSet)

variable [Countable P.DK] [MeasurableSingletonClass P.DK]
variable (fair : ∀ b, S.keys.real {x | bit x = b} = 1/2)
include fair

theorem exact_gap :
    Paper.gap (test bit fee) hkAnswer (kgLaw S.pairs S.keys 3 2) =
      (Groups.coincidence S).toReal * (1/2) := by
  rw [Paper.gap,Atomic.gap,ideal_set,kgLaw,measureReal_prod_prod,
    measureReal_prod_prod,probReal_univ,one_mul,differ _ bit fair,same_rate S]
  have empty : {x | result (test bit fee) hkAnswer true x = true} = ∅ := by
    ext x
    simp [real]
  rw [empty,measureReal_empty,zero_sub,abs_neg,abs_of_nonneg (by positivity)]

theorem exact_advantage :
    4 * Paper.advantage (test bit fee) hkAnswer (kgLaw S.pairs S.keys 3 2) =
      (Groups.coincidence S).toReal := by
  have meas : MeasurableSet {x | result (test bit fee) hkAnswer false x = true} := by
    rw [ideal_set]
    exact MeasurableSet.univ.prod
      ((Groups.same_measurable (P := P) |>.preimage (lastTwo S.pairs).measurable).prod
        (Set.to_countable _).measurableSet)
  have eq := Paper.twice _ _ (kgLaw S.pairs S.keys 3 2) meas
  rw [exact_gap bit fee S fair] at eq
  linarith

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Registration
