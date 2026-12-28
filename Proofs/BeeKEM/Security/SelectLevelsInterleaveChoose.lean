module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveEstimate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact (amplify)

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} {r t w B : Nat}

variable [Fintype I] {events : I → Set Ω}

def any (events : I → Set Ω) (B w : Nat) : Set (Fin (size B w) → Ω) :=
  ⋃ i, passes (events i) (size B w) (w+1)

theorem meas_any (ms : ∀ i, MeasurableSet (events i)) (B w : Nat) :
    MeasurableSet (any events B w) := MeasurableSet.iUnion fun i ↦ measurable_passes (ms i) _ _

noncomputable def chance (μ : Measure Ω) (events : I → Set Ω) (B w : Nat) :=
  (draws μ (size B w)).real (any events B w)

omit [Fintype I] in
theorem lower (ms : ∀ i, MeasurableSet (events i)) (w : Nat) (i : I)
    (small : (16:ℝ) * B * μ.real (events i) ≤ 1) : 3 / 4 ≤ chance μ events B w :=
  (often (ms i) w small).trans (measureReal_mono (Set.subset_iUnion (fun j ↦ passes (events j) (size B w) (w+1)) i))

theorem upper (ms : ∀ i, MeasurableSet (events i)) (bits : Fintype.card I ≤ 2^w)
    (large : ∀ i, 1 ≤ (B : ℝ) * μ.real (events i)) : chance μ events B w ≤ 1 / 2 := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  apply le_trans (sum_le_sum fun i _ ↦ scarce (ms i) w (large i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  calc
    _ ≤ ((2^w : Nat) : ℝ) * (1 / 2^(w+1)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bits) (by positivity)
    _ = 1/2 := by rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]; field_simp

theorem good (ms : ∀ i, MeasurableSet (events i)) (bits : Fintype.card I ≤ 2^w)
    (high : 1 / 2 < chance μ events B w) : ∃ i, (B : ℝ) * μ.real (events i) < 1 := by
  by_contra! no
  exact high.not_ge (upper ms bits no)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Empirical
