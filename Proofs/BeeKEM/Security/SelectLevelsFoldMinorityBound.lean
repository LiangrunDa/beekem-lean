module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinority

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration

open Finset
open scoped ENNReal

namespace Opposing

variable {X I : Type} [Fintype I] [DecidableEq I]

variable (μ : Weights X) (p : X → Prop) (A B : X → Finset I)

noncomputable def mixed : Finset I := univ.filter fun i ↦
  μ.value p < (Fintype.card I:ℝ≥0∞) * (2 * minority μ p A B i)

omit [DecidableEq I] in
theorem mixed_iff (i : I) : i ∈ mixed μ p A B ↔
    μ.value p < (Fintype.card I:ℝ≥0∞) * (2 * weight μ p A i) ∧
    μ.value p < (Fintype.card I:ℝ≥0∞) * (2 * weight μ p B i) := by
  have dist (x y z : ℝ≥0∞) : x * min y z = min (x*y) (x*z) :=
    (show Monotone (fun w ↦ x*w) from fun _ _ le ↦ mul_le_mul_right le x).map_min
  simp only [mixed,mem_filter,mem_univ,true_and,minority,dist,lt_min_iff]

theorem outside :
    2 * (∑ i ∈ univ \ mixed μ p A B, minority μ p A B i) ≤ μ.value p := by
  let R := univ \ mixed μ p A B
  change 2 * (∑ i ∈ R, minority μ p A B i) ≤ μ.value p
  by_cases empty : R = ∅
  · rw [empty,sum_empty,mul_zero]
    exact bot_le
  have pos := (card_pos.mpr (ne_empty_iff_nonempty.mp empty)).trans_le (card_le_univ R)
  apply (ENNReal.mul_le_mul_iff_right
    (show (Fintype.card I:ℝ≥0∞) ≠ 0 by positivity) (ENNReal.natCast_ne_top _)).mp
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ R, μ.value p := by
      refine sum_le_sum fun i hi ↦ le_of_not_gt fun bad ↦ ?_
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
    _ = (R.card:ℝ≥0∞) * μ.value p := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast card_le_univ R) _

theorem best (ok : ∀ x, p x → Disjoint (A x) (B x)) (S : Finset I)
    (half : 2 * (∑ i ∈ univ \ S, minority μ p A B i) ≤ μ.value p) :
    ∃ T, μ.value p ≤ (2:ℝ≥0∞)^(S.card+1) * μ.value (fits p A B T) := by
  obtain ⟨T,_,opt⟩ := S.powerset.exists_max_image
    (fun t ↦ μ.value (fits p A B (fill μ p A B S t))) (powerset_nonempty _)
  let U := fill μ p A B S T
  let L := ∑ i ∈ univ \ S, minority μ p A B i
  have bound : μ.value p ≤ L + (2:ℝ≥0∞)^S.card * μ.value (fits p A B U) := by
    refine (estimate μ p A B ok S).trans (add_le_add le_rfl ?_)
    calc
      _ ≤ ∑ _t ∈ S.powerset, μ.value (fits p A B U) := sum_le_sum opt
      _ = _ := by simp [nsmul_eq_mul]
  have finite := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (μ.bound p)
  refine ⟨U,ENNReal.le_of_add_le_add_right finite ?_⟩
  rw [← two_mul,pow_succ',mul_assoc,add_comm _ (μ.value p)]
  exact (mul_le_mul_right bound 2).trans (by rw [mul_add]; exact add_le_add half le_rfl)

theorem recover (ok : ∀ x, p x → Disjoint (A x) (B x)) :
    ∃ T, μ.value p ≤ (2:ℝ≥0∞)^((mixed μ p A B).card+1) * μ.value (fits p A B T) :=
  best μ p A B ok _ (outside μ p A B)

end Opposing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Concentration
