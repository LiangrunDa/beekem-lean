module

public import Proofs.BeeKEM.Security.OracleOneKeyLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.OneKey

open MeasureTheory Finset
open scoped ENNReal

variable {P : Suite} {W : Type} {r q : Nat}
    [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (ρ : Measure W) (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def rate (A : Program P W) (i : Nat) (b : Bool) : ℝ :=
  (samples ρ kg dk enc A.width).real {x | A.play i b x = true}

noncomputable def prob (A : Program P W) (b : Bool) : ℝ :=
  ((Position.draw A.budget).prod (samples ρ kg dk enc A.width)).real
    {x | A.play x.1 b x.2 = true}

noncomputable def point (C : Batch.HKR P W) (j : Nat) : ℝ :=
  (Batch.law ρ kg dk enc C.count).real {t | stage C j t = true}

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]

variable [Countable W] [MeasurableSingletonClass W]
    [Countable P.SK] [MeasurableSingletonClass P.SK]
    [Countable P.PK] [MeasurableSingletonClass P.PK]
    [Countable P.DK] [MeasurableSingletonClass P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.Coins]

theorem multiply (A : Program P W) (b : Bool) :
    (A.budget : ℝ) * prob ρ kg dk enc A b =
      ∑ i ∈ range A.budget, rate ρ kg dk enc A i b := by
  by_cases zero : A.budget = 0
  · simp only [zero, Nat.cast_zero, zero_mul, range_zero, sum_empty]
  have nz : (A.budget : ℝ) ≠ 0 := by positivity
  rw [prob, measureReal_def, Measure.prod_apply (Set.to_countable _).measurableSet, Position.draw,
    max_eq_left (by omega : 1 ≤ A.budget), Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_range,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  rfl

variable (C : Batch.HKR P W) {K : Keys P} (pair : ∀ᵐ a ∂kg, K.sk a.1 = a.2)

include pair

theorem active_rate (i : Fin C.count) (live : i.val < q) (b : Bool) :
    rate ρ kg dk enc (compile C q) i.val b =
      point ρ kg dk enc C (if b then i.val else i.val+1) := by
  let E := {t | stage C (if b then i.val else i.val+1) t = true}
  have mp := (refresh_preserving ρ kg dk enc i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet
  refine Eq.trans (measureReal_congr ?_) mp
  exact (simulate_ae ρ kg dk enc C i live b pair).mono fun x eq ↦
    iff_of_eq (congrArg (· = true) eq)

theorem difference (i : Nat) (live : i < q) :
    rate ρ kg dk enc (compile C q) i true - rate ρ kg dk enc (compile C q) i false =
      point ρ kg dk enc C i - point ρ kg dk enc C (i+1) := by
  by_cases h : i < C.count
  · exact congrArg₂ (· - ·) (active_rate ρ kg dk enc C pair ⟨i,h⟩ live true)
      (active_rate ρ kg dk enc C pair ⟨i,h⟩ live false)
  · have past := not_lt.mp h
    have next : C.count ≤ i+1 := by omega
    have none : ∀ b, rate ρ kg dk enc (compile C q) i b = 0 := by
      intro b
      change (samples ρ kg dk enc C.count).real {x | (compile C q).play i b x = true} = 0
      rw [show {x : Sample P W C.count | (compile C q).play i b x = true} = ∅ from by
        ext x
        simp only [Set.mem_ofPred, reject C past, Bool.false_eq_true, Set.notMem_empty],
        measureReal_empty]
    simp only [none, point, stage_last C past, stage_last C next, sub_self]

theorem signed (width : C.count ≤ q) :
    (Batch.law ρ kg dk enc C.count).real {t | C.run true t = true} -
      (Batch.law ρ kg dk enc C.count).real {t | C.run false t = true} =
      (q : ℝ) * (prob ρ kg dk enc (compile C q) true - prob ρ kg dk enc (compile C q) false) := by
  change _ = ((compile C q).budget : ℝ) * _
  rw [mul_sub, multiply, multiply, ← sum_sub_distrib]
  change _ = ∑ i ∈ range q, _
  rw [sum_congr rfl (fun i hi ↦ difference ρ kg dk enc C pair i (mem_range.mp hi)),
    sum_range_sub' (point ρ kg dk enc C)]
  simp only [point, stage_zero, stage_last C width]

end Proofs.BeeKEM.Security.Oracle.OneKey
