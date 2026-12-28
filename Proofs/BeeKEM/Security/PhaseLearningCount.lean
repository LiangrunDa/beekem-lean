module

public import Proofs.BeeKEM.Security.CommonSampleMean
public import Proofs.BeeKEM.Security.RetryMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {w t : Nat}

theorem count (p : Fin w → Bool) (t : Nat) :
    (t+1) * (hits p).card * (failed p t).card ≤ w * w^t := by
  have h := CoveringArray.power_step (misses p).card (hits p).card t
  rw [Lottery.Retry.split, pow_succ' w] at h
  exact (Nat.mul_le_mul_left _ (Lottery.Retry.missed p t)).trans
    ((Nat.le_add_left _ _).trans h)

def seen (p : Fin w → Bool) (s : Fin (w^t)) : Prop :=
  ∃ j : Fin t, p (finFunctionFinEquiv.symm s j) = true

theorem not_seen (p : Fin w → Bool) (s : Fin (w^t)) : ¬seen p s ↔ s ∈ failed p t := by
  simp [seen,failed]

noncomputable def rate (p : Fin w → Bool) : ℝ := ((hits p).card : ℝ) / w

theorem rate_nonneg (p : Fin w → Bool) : 0 ≤ rate p := by unfold rate; positivity

theorem no_hit (pos : 0 < w) {a x : ℝ} (ha : 0 ≤ a)
    (p : Fin w → Bool) (t : Nat) (le : x ≤ a * rate p) :
    mean (fun s : Fin (w^t) ↦ if s ∈ failed p t then x else 0) ≤ a / ((t+1 : Nat) : ℝ) := by
  have good : (0 : ℝ) < w := by positivity
  have many : (0 : ℝ) < (w^t : Nat) := by positivity
  have steps : (0 : ℝ) < (t+1 : Nat) := by positivity
  have h : ((t+1 : Nat) : ℝ) * (hits p).card * (failed p t).card ≤
      (w : ℝ) * (w^t : Nat) := by exact_mod_cast count p t
  rw [mean,← Finset.sum_filter]
  have same : (Finset.univ.filter fun s ↦ s ∈ failed p t) = failed p t := by ext; simp
  rw [same,Finset.sum_const,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
    many.le).trans ?_
  rw [rate,← mul_div_assoc,← mul_div_assoc,div_div,div_le_div_iff₀ (mul_pos good many) steps]
  convert mul_le_mul_of_nonneg_left h ha using 1
  ring

end Proofs.BeeKEM.Security.Live.Phase.Learning
