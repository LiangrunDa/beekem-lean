module

public import Proofs.BeeKEM.Security.SelectLevelsBiasBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {t r : Nat}

abbrev Seed (α : Type) (t : Nat) := α → Fin (2*t+1)

def pattern (x : Seed α t) : CoveringArray.Row α := fun a ↦ decide (x a = 0)

def good (t : Nat) (s u : Finset α) : Finset (Seed α t) :=
  univ.filter fun x ↦ (∀ a ∈ s, x a = 0) ∧ ∀ a ∈ u, x a ≠ 0

theorem lower (t : Nat) {s u : Finset α} (apart : Disjoint s u) :
    (2*t)^u.card * (2*t+1)^(Fintype.card α-(s.card+u.card)) ≤ (good t s u).card := by
  let X := (↥u → Fin (2*t)) × ({a // a ∉ s ∪ u} → Fin (2*t+1))
  let build := fun x : X ↦ fun a : α ↦
    if hs : a ∈ s then (0 : Fin (2*t+1)) else
    if hu : a ∈ u then (x.1 ⟨a,hu⟩).succ else x.2 ⟨a,by simp [hs,hu]⟩
  have ok (x : X) : build x ∈ good t s u := by
    refine mem_filter.mpr ⟨mem_univ _,fun a ha ↦ ?_,fun a ha ↦ ?_⟩
    · simp [build,ha]
    have no : a ∉ s := fun yes ↦ disjoint_left.mp apart yes ha
    simp [build,no,ha]
  let f : X → ↥(good t s u) := fun x ↦ ⟨_,ok x⟩
  have inj : Function.Injective f := by
    intro x y eq
    have same (a : α) : build x a = build y a := congrFun (congrArg Subtype.val eq) a
    apply Prod.ext
    · funext a
      have no : a.val ∉ s := fun yes ↦ disjoint_left.mp apart yes a.property
      simpa only [build,dite_eq_right no,dite_eq_left a.property,Fin.succ_inj] using same a.val
    funext a
    have no := not_or.mp (mt mem_union.mpr a.property)
    simpa only [build,dite_eq_right no.1,dite_eq_right no.2] using same a.val
  have card : Fintype.card {a // a ∉ s ∪ u} = Fintype.card α - (s.card+u.card) := by
    rw [Fintype.card_subtype_compl (fun a ↦ a ∈ s ∪ u),Fintype.card_coe,
      card_union_of_disjoint apart]
  simpa only [X,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,card] using
    Fintype.card_le_of_injective f inj

theorem good_bound {s u : Finset α} (apart : Disjoint s u) (small : s.card ≤ r)
    (few : u.card ≤ t*r) :
    Fintype.card (Seed α t) ≤ factor t r * (good t s u).card := by
  have sum := card_le_univ (s ∪ u)
  rw [card_union_of_disjoint apart] at sum
  unfold Seed
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (estimate small few sum).trans (Nat.mul_le_mul_left _ (lower t apart))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
