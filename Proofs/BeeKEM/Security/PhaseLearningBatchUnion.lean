module

public import Proofs.BeeKEM.Security.PhaseLearningJointExceptions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Lottery.Retry (Dense)
open Lottery.AddressSampler (finite)

variable {a w r c : Nat} {β : Type} [Fintype β]

noncomputable def charge (p : Fin w → Bool) (a u : Nat) (s : Fin (w^(a*u))) : ℝ :=
  by
  classical
  exact if Dense a p then (↑(failed p (a*u)) : Set (Fin (w^(a*u)))).indicator (fun _ ↦ 1) s else 0

theorem charge_nonneg (p : Fin w → Bool) (s : Fin (w^(a*r))) : 0 ≤ charge p a r s := by
  unfold charge
  split
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  · exact le_rfl

theorem charge_le (pw : 0 < w) (pa : 0 < a) (p : Fin w → Bool) (u : Nat) :
    mean (charge p a u) ≤ 1 / (2:ℝ)^u := by
  by_cases dense : Dense a p
  · have eq : charge p a u =
        (↑(failed p (a*u)) : Set (Fin (w^(a*u)))).indicator (fun _ ↦ (1:ℝ)) := by
      funext s
      simp [charge,dense]
    rw [eq,← finite_real]
    simp only [measureReal_def,finite,Measure.uniformOfFinset_apply,Finset.mem_coe,
      Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin,
      ENNReal.toReal_div,ENNReal.toReal_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast Lottery.Retry.count pa dense u
  · have zero : charge p a u = fun _ ↦ 0 := by
      funext s
      simp [charge,dense]
    rw [zero,mean_const (Nat.pow_pos pw)]
    positivity

theorem all_charges (pw : 0 < w) (pa : 0 < a) (size : Fintype.card β ≤ 2^c)
    (p : β → Fin w → Bool) (r : Nat) :
    mean (fun s ↦ ∑ b, charge (p b) a (c+r) s) ≤ 1 / (2:ℝ)^r := by
  have swap (f : Fin (w^(a*(c+r))) → β → ℝ) :
      mean (fun s ↦ ∑ b, f s b) = ∑ b, mean (fun s ↦ f s b) := by
    simp only [mean,← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [swap]
  refine (Finset.sum_le_sum (fun b _ ↦ charge_le pw pa (p b) (c+r))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, pow_add]
  have le : (Fintype.card β : ℝ) ≤ 2^c := by exact_mod_cast size
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right le (by positivity)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
