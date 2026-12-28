module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLearnMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

variable [Fintype V] [Nonempty V]

noncomputable def argbest (a : V → Nat) :=
  (exists_max_image univ a univ_nonempty).choose

theorem argbest_spec (a : V → Nat) (v : V) : a v ≤ a (argbest a) :=
  (exists_max_image univ a univ_nonempty).choose_spec.2 v (mem_univ _)

noncomputable def pick (C : V → Finset X) (t : Fin s → X) : V :=
  argbest (fun v ↦ count (C v) t)

theorem choose_eq {Y : Type} {B : V → Finset Y} {u : Fin s → Y}
    (same : ∀ v i, t i ∈ C v ↔ u i ∈ B v) : pick C t = pick B u := by
  unfold pick
  apply congrArg argbest
  funext v
  unfold count
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and,same]

variable [Fintype X]

theorem pick_wins (yes : t ∈ wins (C v) s) : t ∈ wins (C (pick C t)) s :=
  mem_wins.mpr ((mem_wins.mp yes).trans
    (Nat.mul_le_mul_left _ (argbest_spec (fun w ↦ count (C w) t) v)))

omit [Nonempty V] in
theorem union (C : V → Finset X) (s : Nat) :
    ∃ B : Finset (Fin s → X), 2^s * B.card ≤ Fintype.card V * Fintype.card X^s ∧
      ∀ t ∉ B, ∀ v, t ∈ wins (C v) s → Fintype.card X < 16*(C v).card := by
  classical
  let leak := fun v ↦ if 16*(C v).card ≤ Fintype.card X then wins (C v) s else ∅
  have le (v) : 2^s * (leak v).card ≤ Fintype.card X^s := by
    unfold leak
    split
    · exact rare (by assumption) _
    simp
  refine ⟨univ.biUnion leak,?_,?_⟩
  · refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_card_nsmul _ _ _ (fun v _ ↦ le v)).trans_eq (by rw [card_univ,smul_eq_mul])
  intro t out v win
  by_contra! low
  exact out (mem_biUnion.mpr ⟨v,mem_univ _,by simpa only [leak,ite_eq_left low] using win⟩)

theorem generalize (accurate : Fintype.card X * 15 ≤ 16*(C v).card)
    (width : 4*(Fintype.card V + 1) ≤ 2^s) :
    ∃ B : Finset (Fin s → X), 4*B.card ≤ Fintype.card X^s ∧
      ∀ t ∉ B, Fintype.card X < 16*(C (pick C t)).card := by
  classical
  obtain ⟨B,le,step⟩ := union C s
  have miss : 16*((C v)ᶜ).card ≤ Fintype.card X := by
    rw [card_compl]
    omega
  let E := B ∪ wins (C v)ᶜ s
  have bound : 2^s * E.card ≤ (Fintype.card V + 1)*Fintype.card X^s := by
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    rw [mul_add,add_mul,one_mul]
    exact Nat.add_le_add le (rare miss s)
  refine ⟨E,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (Fintype.card V))
    rw [← mul_assoc,mul_comm _ 4]
    exact (Nat.mul_le_mul_right _ width).trans bound
  intro t out
  have no := not_or.mp (mt mem_union.mpr out)
  exact step t no.1 _ (pick_wins (C := C) ((either (C v) t).resolve_right no.2))

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
