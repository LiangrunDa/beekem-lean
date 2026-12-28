module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumFibers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Concentration.Weights

variable {X I J : Type} {B n : Nat}

variable (μ : Weights X) (p : X → Prop) [Fintype I] [Nonempty I]
    (f : X → Finset I)

omit [Fintype I] [Nonempty I] in
theorem zero_fiber {s : Finset I} (none : ¬∃ x, p x ∧ f x = s) :
    μ.value (fun x ↦ p x ∧ f x = s) = 0 := by
  have eq : (fun x ↦ p x ∧ f x = s) = fun _ ↦ False := by
    funext x
    exact propext (iff_false_intro (fun yes ↦ none ⟨x,yes⟩))
  rw [eq,μ.empty]

theorem rare_choice (low : ∀ x, p x → B * (f x).card ≤ Fintype.card I) :
    ∃ i, (B : ℝ≥0∞) * μ.value (fun x ↦ p x ∧ i ∈ f x) ≤ μ.value p := by
  classical
  let h := fun i ↦ μ.value (fun x ↦ p x ∧ i ∈ f x)
  obtain ⟨i,_,best⟩ := univ.exists_min_image h univ_nonempty
  refine ⟨i,(ENNReal.mul_le_mul_iff_right
    (by exact_mod_cast (Fintype.card_pos (α := I)).ne' : (Fintype.card I : ℝ≥0∞) ≠ 0)
    (by finiteness)).mp ?_⟩
  have le : (Fintype.card I : ℝ≥0∞) * h i ≤ ∑ j, h j := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun j hj ↦ best j hj)
  rw [mul_left_comm]
  refine (mul_le_mul_right le (B : ℝ≥0∞)).trans ?_
  unfold h
  rw [μ.count_sum p f,μ.fibers p f,mul_sum,mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases yes : ∃ x, p x ∧ f x = s
  · obtain ⟨x,hx,rfl⟩ := yes
    rw [← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast low x hx) _
  rw [μ.zero_fiber p f yes,mul_zero,mul_zero,mul_zero]

theorem frequent_choice (high : ∀ x, p x → Fintype.card I ≤ B * (f x).card) :
    ∃ i, μ.value p ≤ (B : ℝ≥0∞) * μ.value (fun x ↦ p x ∧ i ∈ f x) := by
  classical
  let h := fun i ↦ μ.value (fun x ↦ p x ∧ i ∈ f x)
  obtain ⟨i,_,best⟩ := univ.exists_max_image h univ_nonempty
  refine ⟨i,(ENNReal.mul_le_mul_iff_right
    (by exact_mod_cast (Fintype.card_pos (α := I)).ne' : (Fintype.card I : ℝ≥0∞) ≠ 0)
    (by finiteness)).mp ?_⟩
  have le : ∑ j, h j ≤ (Fintype.card I : ℝ≥0∞) * h i := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun j hj ↦ best j hj)
  rw [mul_left_comm (Fintype.card I : ℝ≥0∞) (B : ℝ≥0∞)]
  refine le_trans ?_ (mul_le_mul_right le (B : ℝ≥0∞))
  unfold h
  rw [μ.count_sum p f,μ.fibers p f,mul_sum,mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases yes : ∃ x, p x ∧ f x = s
  · obtain ⟨x,hx,rfl⟩ := yes
    rw [← mul_assoc (B : ℝ≥0∞),← Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast high x hx) _
  rw [μ.zero_fiber p f yes,mul_zero,mul_zero,mul_zero]

end Concentration.Weights

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
