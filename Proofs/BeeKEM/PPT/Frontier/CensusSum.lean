module

public import Proofs.BeeKEM.PPT.Frontier.CensusBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Classical Finset

variable {α : Type} {n : Nat}

theorem fiber_sum [DecidableEq α] (X : Fin n → α × Bool) (F : α → Prop) (L : Finset α)
    (cover : ∀ i, (X i).2 = true → F (X i).1 → (X i).1 ∈ L) :
    (∑ l ∈ L.filter F, (univ.filter fun j ↦ X j = (l,true)).card) =
      (univ.filter fun j ↦ (X j).2 = true ∧ F (X j).1).card := by
  let kept := univ.filter fun j ↦ (X j).2 = true ∧ F (X j).1
  have maps : Set.MapsTo (fun i ↦ (X i).1) (kept : Set (Fin n)) (L.filter F) := by
    intro i hi
    obtain ⟨yes,good⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨cover i yes good,good⟩
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise maps).symm
  refine sum_congr rfl fun l hl ↦ congrArg card ?_
  ext j
  simp only [kept,mem_filter,mem_univ,true_and]
  constructor
  · intro eq
    rw [eq]
    exact ⟨⟨rfl,(mem_filter.mp hl).2⟩,rfl⟩
  exact fun h ↦ Prod.ext h.2 h.1.1

theorem relative (L : Finset α) (a b c d : α → ℝ) (ε : ℝ) (pos : 0 ≤ ε)
    (ha : ∑ x ∈ L, a x ≤ 1) (hb : ∑ x ∈ L, b x ≤ 1)
    (hc : ∑ x ∈ L, c x ≤ 1) (hd : ∑ x ∈ L, d x ≤ 1)
    (ok : ∀ x ∈ L, |(a x - b x) - (c x - d x)| ≤ ε * (a x + b x + c x + d x)) :
    |∑ x ∈ L, ((a x - b x) - (c x - d x))| ≤ 4 * ε := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ok).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, mul_comm 4 ε]
  exact mul_le_mul_of_nonneg_left (by linarith) pos

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
