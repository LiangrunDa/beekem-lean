module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceBase
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence

open Finset

theorem delta_zero (f : Finset Nat → ℝ) (R B : Finset Nat) (sub : B ⊆ R)
    (outside : ¬ B ⊆ support f R) : Polar.delta f B = 0 := by
  classical
  obtain ⟨x, hx, absent⟩ := not_subset.mp outside
  have fixed : ∀ J ⊆ R, f (insert x J) = f J := by
    intro J hJ
    by_contra ne
    exact absent (mem_filter.mpr ⟨sub hx, J, hJ, ne⟩)
  have fresh := notMem_erase x B
  rw [← insert_erase hx, Polar.delta, sum_powerset_insert fresh, ← sum_add_distrib]
  refine sum_eq_zero fun J hJ ↦ ?_
  have incl := mem_powerset.mp hJ
  have le := card_le_card incl
  rw [fixed J ((incl.trans (erase_subset x B)).trans sub), card_insert_of_notMem fresh,
    card_insert_of_notMem (notMem_mono incl fresh), Nat.add_sub_add_right,
    show (B.erase x).card + 1 - J.card = (B.erase x).card - J.card + 1 by omega,
    pow_succ, mul_neg_one, neg_mul, neg_add_cancel]

theorem recover (f : Finset Nat → ℝ) (R D : Finset Nat) (sub : D ⊆ R) (d : Nat)
    (small : (support f R ∩ D).card ≤ d) :
    (∑ B ∈ R.powerset, if B.card ≤ d ∧ B ⊆ D then Polar.delta f B else 0) = f D := by
  rw [← sum_filter]
  refine Eq.trans ?_ (Polar.expansion f D)
  refine sum_subset (fun B hB ↦ mem_powerset.mpr (mem_filter.mp hB).2.2) ?_
  intro B hB excluded
  have inside := mem_powerset.mp hB
  refine delta_zero f R B (inside.trans sub) fun active ↦ ?_
  have le := (card_le_card (subset_inter active inside)).trans small
  exact excluded (mem_filter.mpr ⟨powerset_mono.mpr sub hB, le, inside⟩)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence
