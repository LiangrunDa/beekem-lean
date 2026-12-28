module

public import Proofs.BeeKEM.Security.PhaseLearningTeachRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.AddressSampler (finite)

variable {w t : Nat} {α : Type}

theorem mean_entry (pw : 0 < w) (j : Fin t) (f : Fin w → ℝ) :
    mean (fun s : Fin (w^t) ↦ f (finFunctionFinEquiv.symm s j)) = mean f := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ t =>
    have h := sum_apart (fun (_ : Fin t → Fin w) a ↦ f a) j
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    unfold mean
    rw [← Equiv.sum_comp finFunctionFinEquiv]
    simp only [Equiv.symm_apply_apply,h,Nat.cast_pow,pow_succ]
    field_simp
    rw [Nat.cast_mul,Nat.cast_pow]
    ring

def spoilt (E : Set α) (Y : Fin w → α) (s : Fin (w^t)) : Prop := ∃ j, list Y s j ∈ E

theorem train_bad (pw : 0 < w) (E : Set α) (Y : Fin w → α) (t : Nat) :
    mean ({s : Fin (w^t) | spoilt E Y s}.indicator (fun _ ↦ (1 : ℝ))) ≤
      t * (finite (Fin w)).real (Y ⁻¹' E) := by
  classical
  let f := (Y ⁻¹' E).indicator (fun _ ↦ (1 : ℝ))
  refine le_trans (b := mean fun s : Fin (w^t) ↦
    ∑ j : Fin t, f (finFunctionFinEquiv.symm s j)) ?_ ?_
  · apply Common.Sample.mean_le
    intro s
    have nn (a) : 0 ≤ f a := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) a
    by_cases h : spoilt E Y s
    · rw [Set.indicator_of_mem (show s ∈ {s | spoilt E Y s} from h)]
      obtain ⟨j,hit⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ nn _) (Finset.mem_univ j))
      exact le_of_eq (Set.indicator_of_mem
        (show finFunctionFinEquiv.symm s j ∈ Y ⁻¹' E from hit) (fun _ ↦ (1 : ℝ))).symm
    · rw [Set.indicator_of_notMem (show s ∉ {s | spoilt E Y s} from h)]
      exact Finset.sum_nonneg fun _ _ ↦ nn _
  · rw [mean_sum,finite_real]
    simp only [mean_entry pw, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,f,le_refl]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
