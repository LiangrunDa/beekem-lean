import Scratch.BeeKEMPPT.Research.fresh_machine.Causal
import Scratch.BeeKEMPPT.Research.fresh_probability.Pajor

noncomputable section

namespace BeeKEM.Causal

open Finset Research.FreshProbability.Pajor
open scoped BigOperators Classical

variable {n : ℕ}

def deficit (S : Row n → Prop) (I : Finset (Fin n)) : ℝ :=
  if possible S (bitEquiv _ I) then 0 else 1

theorem deficit_nonneg (S : Row n → Prop) (I : Finset (Fin n)) : 0 ≤ deficit S I := by
  unfold deficit
  split <;> norm_num

theorem deficit_mono (S : Row n → Prop) : Monotone (deficit S) := by
  intro I J hij
  by_cases hp : possible S (bitEquiv _ J)
  · have hi : possible S (bitEquiv _ I) :=
      downward S _ _ (fun i hi ↦ by simpa [bitEquiv] using hij (show i ∈ I by
        simpa [bitEquiv] using hi)) hp
    simp [deficit,hi,hp]
  · unfold deficit
    rw [ite_eq_right hp]
    split <;> norm_num

theorem mean_deficit (S : Row n → Prop) :
    (𝔼 I, deficit S I) = 𝔼 u, if S u then (0:ℝ) else 1 := by
  calc
    _ = 𝔼 m, if possible S m then (0:ℝ) else 1 :=
      Fintype.expect_equiv (bitEquiv (Fin n)) _ _ fun _ ↦ rfl
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
      exact congrArg (fun x : ℝ ↦ x / Fintype.card (Row n)) (holes_possible S)

theorem level_tail (S : Row n → Prop) (k : ℕ) :
    tail (Fin n) k * onLevel k (deficit S) ≤ 𝔼 u, if S u then (0:ℝ) else 1 :=
  (tail_mul_level_le_mean _ (deficit_nonneg S) (deficit_mono S) k).trans_eq (mean_deficit S)

theorem uniform_half (S : Row n → Prop) (k : ℕ) (hk : 2*k ≤ n) :
    (𝔼 I ∈ (univ : Finset (Fin n)).powersetCard k,
      if ∃ F, Fits S (fun i ↦ decide (i ∈ I)) F then (0:ℝ) else 1) ≤
      2 * 𝔼 u, if S u then (0:ℝ) else 1 := by
  have h := level_le_two_mul_mean _ (deficit_nonneg S) (deficit_mono S) k (by simpa)
  rw [mean_deficit] at h
  simpa only [onLevel,deficit,possible_iff,bitEquiv,Equiv.coe_fn_mk] using h

theorem arbitrary_context {Ω : Type*} [Fintype Ω]
    (S : Ω → Row n → Prop) (k : ℕ) (hk : 2*k ≤ n) :
    (𝔼 z, 𝔼 I ∈ (univ : Finset (Fin n)).powersetCard k,
      if ∃ F, Fits (S z) (fun i ↦ decide (i ∈ I)) F then (0:ℝ) else 1) ≤
      2 * 𝔼 z, 𝔼 u, if S z u then (0:ℝ) else 1 := by
  rw [mul_expect]
  exact expect_le_expect fun z _ ↦ uniform_half _ _ hk

end BeeKEM.Causal
