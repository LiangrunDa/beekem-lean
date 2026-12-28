module

public import Proofs.BeeKEM.PPT.Frontier.BeforeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before

theorem family_card {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (F : Finset β) (base : Finset α) (e : Nat) (f : Finset α → β)
    (cover : ∀ b ∈ F, ∃ E : Finset α, E.card ≤ e ∧ f (base ∪ E) = b) :
    F.card ≤ (Fintype.card α + 1)^e := by
  let entries (v : Fin e → Option α) := Finset.univ.filter (fun a ↦ ∃ i, v i = some a)
  let decode (v : Fin e → Option α) := f (base ∪ entries v)
  have subset : F ⊆ Finset.univ.image decode := by
    intro b hb
    obtain ⟨E,he,rfl⟩ := cover b hb
    let idx : E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
    let v (j : Fin e) : Option α :=
      if h : j.val < E.card then some (idx.symm ⟨j.val,h⟩).val else none
    refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,?_⟩
    have eq : entries v = E := by
      ext a
      simp only [entries,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj⟩
        by_cases lt : j.val < E.card
        · unfold v at hj
          rw [dite_eq_left lt] at hj
          exact (Option.some.inj hj) ▸ (idx.symm ⟨j.val,lt⟩).property
        simp only [v,lt,dite_false,reduceCtorEq] at hj
      intro ha
      let i := idx ⟨a,ha⟩
      refine ⟨i.castLE he,?_⟩
      change (if h : i.val < E.card then some (idx.symm ⟨i.val,h⟩).val else none) = some a
      rw [dite_eq_left i.isLt]
      exact congrArg (fun x : E ↦ some x.val) (idx.symm_apply_apply ⟨a,ha⟩)
    exact congrArg (fun s ↦ f (base ∪ s)) eq
  refine (Finset.card_le_card subset).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before
