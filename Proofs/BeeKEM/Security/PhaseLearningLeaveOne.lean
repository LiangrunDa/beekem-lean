module

public import Proofs.BeeKEM.Security.PhaseLearningMass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {w t : Nat} {α : Type}

def omitAt (i : Fin (t+1)) (x : Fin (t+1) → α) : Fin t → α :=
  fun j ↦ x (i.succAbove j)

def apart (w : Nat) (i : Fin (t+1)) : (Fin (t+1) → Fin w) ≃ Fin w × Fin (w^t) :=
  (Fin.insertNthEquiv (fun _ ↦ Fin w) i).symm.trans
    ((Equiv.refl (Fin w)).prodCongr finFunctionFinEquiv)

theorem sum_apart (f : (Fin t → Fin w) → Fin w → ℝ) (i : Fin (t+1)) :
    (∑ x : Fin (t+1) → Fin w, f (omitAt i x) (x i)) =
      ∑ s : Fin (w^t), ∑ a, f (finFunctionFinEquiv.symm s) a := by
  let g := fun r : Fin w × Fin (w^t) ↦ f (finFunctionFinEquiv.symm r.2) r.1
  have eq : ∀ x, f (omitAt i x) (x i) = g (apart w i x) := by
    intro x
    change _ = f (finFunctionFinEquiv.symm (finFunctionFinEquiv (omitAt i x))) (x i)
    rw [Equiv.symm_apply_apply]
  simp_rw [eq]
  rw [Equiv.sum_comp (apart w i) g,Fintype.sum_prod_type,Finset.sum_comm]

theorem leave_one (pos : 0 < w) (f : (Fin t → Fin w) → Fin w → ℝ) (D : ℝ)
    (cost : ∀ x : Fin (t+1) → Fin w, ∑ i, f (omitAt i x) (x i) ≤ D) :
    mean (fun s : Fin (w^t) ↦ mean (f (finFunctionFinEquiv.symm s))) ≤
      D / ((t+1 : Nat) : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ cost x)
  rw [Finset.sum_comm] at h
  simp_rw [sum_apart] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] at h
  unfold mean
  rw [← Finset.sum_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm, mul_comm D, ← Nat.cast_mul,← pow_succ' w]
  exact h

end Proofs.BeeKEM.Security.Live.Phase.Learning
