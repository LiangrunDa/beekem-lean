module

public import Proofs.BeeKEMVariants.D1.Probe.Mass

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

noncomputable section

def stamp (q : ℕ) (T : Finset A) (v : A → V) : Fin q → Option (A × V) := by
  classical
  exact fun i ↦ ((T.image fun a ↦ (a,v a)).toList)[i.val]?

theorem contains {T : Finset A} {v : A → V} (small : T.card ≤ q) (a : A) (u : V) :
    (∃ i, stamp q T v i = some (a,u)) ↔ a ∈ T ∧ v a = u := by
  classical
  let c := T.image fun a ↦ (a,v a)
  have len : c.toList.length ≤ q := by rw [length_toList];exact card_image_le.trans small
  have iff : (∃ i, stamp q T v i = some (a,u)) ↔ (a,u) ∈ c.toList := by
    rw [List.mem_iff_getElem?]
    constructor
    · exact fun ⟨i,h⟩ ↦ ⟨i.val,h⟩
    · rintro ⟨i,h⟩
      exact ⟨⟨i,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).choose len⟩,h⟩
  rw [iff,mem_toList]
  simp [c]

theorem fiber {Y H : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (G : Finset Y) (tag : Y → H) :
    ∃ g : Finset Y, G.card ≤ Fintype.card H * g.card ∧ g ⊆ G ∧
      ∀ y ∈ g, ∀ z ∈ g, tag y = tag z := by
  obtain ⟨h,hg⟩ := some_heavy (fun h ↦ (G.filter fun y ↦ tag y = h).card)
  rw [sum_card_fiberwise_eq_card_filter] at hg
  simp only [mem_univ,filter_true] at hg
  refine ⟨_,hg,filter_subset _ _,?_⟩
  exact fun _ hy _ hz ↦ (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm

end

end BeeKEMVariants.Dynamic.Probe
