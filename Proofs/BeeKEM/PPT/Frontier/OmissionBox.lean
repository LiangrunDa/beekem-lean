module

public import Proofs.BeeKEM.PPT.Frontier.OmissionBase
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission

open Finset

private theorem column_box (C : Finset Nat → Prop) (R D : Finset Nat)
    (f : Finset Nat → ℝ) (sub : D ⊆ R) (iffD : ∀ I ⊆ R, C I ↔ I ⊆ D)
    (X : Finset Nat) (inside : X ⊆ R) :
    column C R f X = if X = R \ D then f D else 0 := by
  classical
  have cut : (X ∩ D).powerset = X.powerset.filter (fun B ↦ B ⊆ D) := by
    ext B
    simp only [mem_powerset, subset_inter_iff, mem_filter]
  have form : column C R f X =
      (∑ B ∈ (X ∩ D).powerset, (-1 : ℝ) ^ B.card) *
        (if R \ X ⊆ D then f (R \ X) else 0) := by
    rw [column, sum_mul, cut, sum_filter]
    refine sum_congr rfl fun B hB ↦ ?_
    have incl := union_subset (show R \ X ⊆ R from sdiff_subset)
      ((mem_powerset.mp hB).trans inside)
    rw [if_congr ((iffD _ incl).trans union_subset_iff) rfl rfl]
    by_cases keep : B ⊆ D <;> simp [keep]
  rw [form]
  by_cases eq : X = R \ D
  · simp [eq, Finset.sdiff_sdiff_eq_self sub]
  rw [ite_eq_right eq]
  by_cases left : R \ X ⊆ D
  · have active : (X ∩ D).Nonempty := by
      apply ne_empty_iff_nonempty.mp
      intro empty
      apply eq
      refine Subset.antisymm (subset_sdiff.mpr ⟨inside, disjoint_iff_inter_eq_empty.mpr empty⟩) ?_
      rw [← Finset.sdiff_sdiff_eq_self inside]
      exact sdiff_subset_sdiff (Subset.refl _) left
    have cancel : (∑ B ∈ (X ∩ D).powerset, (-1 : ℝ) ^ B.card) = 0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty active
    rw [cancel, zero_mul]
  rw [ite_eq_right left, mul_zero]

theorem total_box (C : Finset Nat → Prop) (R D : Finset Nat) (f : Finset Nat → ℝ)
    (d : Nat) (sub : D ⊆ R) (iffD : ∀ I ⊆ R, C I ↔ I ⊆ D) :
    total C R f d = if (R \ D).card ≤ d then f D else 0 := by
  rw [total, Polar.by_order, sum_eq_single_of_mem (R \ D) (mem_powerset.mpr sdiff_subset)]
  · rw [column_box C R D f sub iffD _ sdiff_subset, ite_eq_left rfl]
  intro X hX ne
  rw [column_box C R D f sub iffD X (mem_powerset.mp hX), ite_eq_right ne, ite_self]

theorem total_zero (C : Finset Nat → Prop) (R : Finset Nat) (f : Finset Nat → ℝ)
    (d : Nat) (none : ∀ I ⊆ R, C I → d < (R \ I).card) : total C R f d = 0 := by
  classical
  rw [total, Polar.by_order]
  refine sum_eq_zero fun X hX ↦ ?_
  split
  · rename_i le
    have inside := mem_powerset.mp hX
    unfold column
    refine sum_eq_zero fun B hB ↦ ?_
    have incl := union_subset (show R \ X ⊆ R from sdiff_subset)
      ((mem_powerset.mp hB).trans inside)
    have bound : R \ ((R \ X) ∪ B) ⊆ X := by
      calc
        _ ⊆ R \ (R \ X) := sdiff_subset_sdiff (Subset.refl _) subset_union_left
        _ = X := Finset.sdiff_sdiff_eq_self inside
    have off : ¬ C ((R \ X) ∪ B) := fun ok ↦
      (not_lt_of_ge ((card_le_card bound).trans le)) (none _ incl ok)
    rw [ite_eq_right off, mul_zero]
  · rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission
