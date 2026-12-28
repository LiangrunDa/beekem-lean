module

public import Proofs.BeeKEM.Security.PhaseLearningTeachTrain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite)
open Teach (spoilt train_bad)

variable {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t w D : Nat} {X : Ω → α} {Y : Fin w → α} {serve : (Fin t → α) → α → Prop}
    {bad : Set α}

theorem exceptions (pos : 0 < w) (lawful : Matched μ X Y)
    (limit : Limit Set.univ serve D) (E : Fin (w^t) → Set Ω)
    (ok : ∀ s ω, ω ∈ E s → ¬spoilt bad Y s → X ω ∉ bad → ¬serve (list Y s) (X ω)) :
    mean (fun s ↦ μ.real (E s)) ≤
      ((t+1 : Nat) : ℝ) * μ.real (X ⁻¹' bad) + D / ((t+1 : Nat) : ℝ) := by
  classical
  let charged := {s : Fin (w^t) | spoilt bad Y s}
  let penalty := charged.indicator (fun _ ↦ (1 : ℝ))
  let miss := fun s : Fin (w^t) ↦ {ω | X ω ∈ Set.univ ∧ ¬serve (list Y s) (X ω)}
  have each (s) : μ.real (E s) ≤ (penalty s + μ.real (X ⁻¹' bad)) + μ.real (miss s) := by
    by_cases spoil : s ∈ charged
    · rw [show penalty s = 1 from Set.indicator_of_mem spoil _]
      have le : μ.real (E s) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
      exact le.trans ((le_add_of_nonneg_right measureReal_nonneg).trans
        (le_add_of_nonneg_right measureReal_nonneg))
    rw [show penalty s = 0 from Set.indicator_of_notMem spoil _,zero_add]
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω lost
    by_cases h : X ω ∈ bad
    · exact Or.inl h
    exact Or.inr ⟨Set.mem_univ _,ok s ω lost spoil h⟩
  refine (Common.Sample.mean_le each).trans ?_
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Nat.pow_pos pos)]
  refine add_le_add ?_ (limit.held_out pos lawful)
  rw [lawful,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (train_bad pos bad Y t) le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
