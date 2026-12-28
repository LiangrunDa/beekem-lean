module

public import Mathlib.Data.Fintype.EquivFin
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyBalanced

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Wide.Select.Lottery.Retry (mean_diff)

variable {α : Type*} [Fintype α] {u v w : Nat}

variable (p q : α → Bool)

theorem align (le : (yes p).card ≤ (yes q).card) :
    ∃ σ : Equiv.Perm α, ∀ i, p i = true → q (σ i) = true := by
  classical
  obtain ⟨s,sub,eq⟩ := Finset.exists_subset_card_eq le
  let l := fun a ↦ a ∈ yes p
  let r := fun a ↦ a ∈ s
  let e : {a // l a} ≃ {a // r a} := Finset.equivOfCardEq eq.symm
  have card : Fintype.card {a // ¬ l a} = Fintype.card {a // ¬ r a} := by
    rw [Fintype.card_subtype_compl l, Fintype.card_subtype_compl r,Fintype.card_congr e]
  let f := Fintype.equivOfCardEq card
  refine ⟨Equiv.subtypeCongr e f,fun i hi ↦ ?_⟩
  have hi' : l i := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  simp only [Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi',
    Equiv.sumCongr_apply,Equiv.sumCompl_apply_inl,Sum.map_inl]
  exact (Finset.mem_filter.mp (sub (e ⟨i,hi'⟩).property)).2

def unmatched (σ : Equiv.Perm α) := (yes (fun i ↦ p i != q (σ i))).card

theorem shifted (σ : Equiv.Perm α) : (yes (q ∘ σ)).card = (yes q).card := by
  simp only [yes,Finset.card_filter]
  exact Equiv.sum_comp σ (fun i ↦ if q i then (1 : Nat) else 0)

theorem unmatched_le (σ : Equiv.Perm α) :
    (yes p).card ≤ (yes q).card + unmatched p q σ := by
  rw [← shifted q σ]
  simp only [unmatched,yes,Finset.card_filter,← Finset.sum_add_distrib,Function.comp_apply]
  exact Finset.sum_le_sum fun i _ ↦ by cases p i <;> cases q (σ i) <;> decide

theorem unmatched_symm (σ : Equiv.Perm α) : unmatched p q σ = unmatched q p σ.symm := by
  unfold unmatched
  rw [← shifted (fun i ↦ q i != p (σ.symm i)) σ]
  exact congrArg (fun r ↦ (yes r).card) (funext fun i ↦ by
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact bne_comm)

theorem least (σ : Equiv.Perm α) :
    Nat.dist (yes p).card (yes q).card ≤ unmatched p q σ := by
  have h₁ := unmatched_le p q σ
  have h₂ := unmatched_le q p σ.symm
  rw [← unmatched_symm] at h₂
  unfold Nat.dist
  omega

theorem attain (le : (yes p).card ≤ (yes q).card) :
    ∃ σ : Equiv.Perm α, unmatched p q σ = (yes q).card - (yes p).card := by
  obtain ⟨σ,sub⟩ := align p q le
  have eq : unmatched p q σ + (yes p).card = (yes q).card := by
    rw [← shifted q σ]
    simp only [unmatched,yes,Finset.card_filter,← Finset.sum_add_distrib,Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := sub i
    revert h
    cases p i <;> cases q (σ i) <;> decide
  exact ⟨σ,by omega⟩

theorem optimum :
    ∃ σ : Equiv.Perm α, unmatched p q σ = Nat.dist (yes p).card (yes q).card := by
  rcases le_total (yes p).card (yes q).card with le|le
  · rw [Nat.dist_eq_sub_of_le le]
    exact attain p q le
  · obtain ⟨σ,h⟩ := attain q p le
    exact ⟨σ.symm,by rw [← unmatched_symm,h,Nat.dist_eq_sub_of_le_right le]⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally
