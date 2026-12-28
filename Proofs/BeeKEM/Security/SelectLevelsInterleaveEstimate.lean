module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {r t w B : Nat}

def size (B w : Nat) := 4 * B * (w+1)

theorem count_bound (ms : MeasurableSet s) (t r : Nat) :
    (1 - (draws μ t).real (passes s t r)) * r ≤ t * μ.real s := by
  have ok := (measurable_passes ms t r).compl
  rw [← probReal_compl_eq_one_sub (measurable_passes ms t r),← mean ms,← smul_eq_mul,
    ← integral_indicator_const _ ok]
  refine integral_mono ((integrable_const _).indicator ok) (int_count ms _) fun x ↦ ?_
  by_cases yes : x ∈ passes s t r
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr yes)]
    positivity
  rw [Set.indicator_of_mem (Set.mem_compl yes)]
  exact Nat.cast_le.mpr (le_of_not_ge (show ¬(slips s x).card ≤ r from yes))

theorem often (ms : MeasurableSet s) (w : Nat) (small : (16 : ℝ) * B * μ.real s ≤ 1) :
    3 / 4 ≤ (draws μ (size B w)).real (passes s (size B w) (w+1)) := by
  apply le_of_mul_le_mul_right _ (show 0 < ((w+1 : Nat) : ℝ) by positivity)
  have le := count_bound (μ := μ) ms (size B w) (w+1)
  have up := mul_le_mul_of_nonneg_right small (show 0 ≤ ((w+1 : Nat) : ℝ) by positivity)
  unfold size at *
  push_cast at *
  linarith

theorem scarce (ms : MeasurableSet s) (w : Nat) (large : 1 ≤ (B : ℝ) * μ.real s) :
    (draws μ (size B w)).real (passes s (size B w) (w+1)) ≤ 1 / (2:ℝ)^(w+1) := by
  have cap : μ.real s ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have half := amplify (B := 2*B) (2*w+1) (p := μ.real s / 2)
    (by positivity) (by linarith) (by push_cast; linarith)
  rw [show 2*B*(2*w+1+1) = size B w by unfold size; ring] at half
  apply le_of_mul_le_mul_right _ (show 0 < (1/2:ℝ)^(w+1) by positivity)
  refine (moment_bound ms _ _).trans (half.trans_eq ?_)
  rw [show 2*w+1+1 = (w+1)+(w+1) by omega,pow_add,div_pow,one_pow]
  field_simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
