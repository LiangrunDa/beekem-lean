module

public import Proofs.BeeKEM.Security.PhaseLearningBatchUnion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.Retry (Dense)
open Lottery.AddressSampler (finite)

variable {a w c : Nat} {α Ω β : Type} [Fintype β]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Fin w → α}

theorem dense_of_mass (pw : 0 < w) (pa : 0 < a)
    (p : Fin w → Bool) (h : 1 / (a:ℝ) ≤ rate p) : Dense a p := by
  unfold rate at h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  exact_mod_cast h

theorem generalize (pw : 0 < w) (pa : 0 < a) (size : Fintype.card β ≤ 2^c)
    (lawful : Matched μ X Y) (E : β → Set α) (r : Nat)
    (model : Fin (w^(a*(c+r))) → β) (cost : Fin (w^(a*(c+r))) → ℝ)
    (nn : ∀ s, 0 ≤ cost s)
    (bad : ∀ s j, list Y s j ∈ E (model s) → 1 ≤ cost s) :
    mean (fun s ↦ μ.real (X ⁻¹' E (model s))) ≤
      mean cost + 1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  classical
  let p (b : β) (i : Fin w) := decide (Y i ∈ E b)
  have eq (b) : μ.real (X ⁻¹' E b) = rate (p b) := by
    rw [lawful,← rate_eq]
    simp only [p,decide_eq_true_eq,Set.preimage]
  let loss (s) := μ.real (X ⁻¹' E (model s))
  let pay (s) := ∑ b, charge (p b) a (c+r) s
  have le (s) : loss s ≤ (cost s + pay s) + 1 / (a:ℝ) := by
    have pos : 0 ≤ pay s := Finset.sum_nonneg fun _ _ ↦ charge_nonneg _ _
    by_cases hi : 1 / (a:ℝ) ≤ loss s
    · have lo : loss s ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
      refine lo.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
      by_cases missed : ∃ j, list Y s j ∈ E (model s)
      · obtain ⟨j,h⟩ := missed
        exact (bad s j h).trans (le_add_of_nonneg_right pos)
      refine le_trans ?_ (le_add_of_nonneg_left (nn s))
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun b ↦ charge (p b) a (c+r) s) (fun _ _ ↦ charge_nonneg _ _)
        (Finset.mem_univ (model s)))
      have high := dense_of_mass pw pa (p (model s)) (hi.trans_eq (eq (model s)))
      have fail : s ∈ failed (p (model s)) (a*(c+r)) := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,fun j ↦ decide_eq_false fun h ↦ missed ⟨j,h⟩⟩
      simp [charge, high, fail]
    exact (le_of_not_ge hi).trans (le_add_of_nonneg_left (add_nonneg (nn s) pos))
  refine (Common.Sample.mean_le le).trans ?_
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Nat.pow_pos pw)]
  exact add_le_add (add_le_add le_rfl (all_charges pw pa size p r)) le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
