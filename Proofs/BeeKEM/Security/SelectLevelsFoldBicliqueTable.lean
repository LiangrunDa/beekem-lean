module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueDelete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open Finset

namespace Biclique

variable {X V : Type}

variable [Fintype V] [Fintype X] (left right : V → X → Prop)

def Clash (x y : X) := ∃ v, left v x ∧ right v y

def Fits (T : Finset V) (x : X) :=
  ∀ v, (left v x → v ∈ T) ∧ (right v x → v ∉ T)

noncomputable def edges : Finset (X × X) := by
  classical
  exact univ.filter fun p ↦ Clash left right p.1 p.2

noncomputable def failures (T : Finset V) : Finset X := by
  classical
  exact univ.filter fun x ↦ ¬ Fits left right T x

omit [Fintype V] in
theorem edge_iff {x y : X} : (x,y) ∈ edges left right ↔ Clash left right x y := by
  classical
  simp [edges]

omit [Fintype V] in
theorem fail_iff {T : Finset V} {x : X} : x ∈ failures left right T ↔ ¬ Fits left right T x := by
  classical
  simp [failures]

theorem select :
    ∃ T : Finset V, (failures left right T).card^2 ≤ Fintype.card V * (edges left right).card := by
  classical
  have all : Recorded left right univ univ (edges left right) :=
    fun v _ _ _ _ _ a b ↦ (edge_iff ..).mpr ⟨v,a,b⟩
  obtain ⟨D,_,small,sep⟩ := prune left right all
  let T := univ.filter fun v ↦ ∃ x, x ∉ D ∧ left v x
  rw [card_univ] at small
  refine ⟨T,le_trans (Nat.pow_le_pow_left (card_le_card ?_) 2) small⟩
  intro x e
  by_contra keep
  apply (fail_iff left right).mp e
  intro v
  refine ⟨fun yes ↦ mem_filter.mpr ⟨mem_univ _,x,keep,yes⟩,?_⟩
  intro no mem
  obtain ⟨y,good,on⟩ := (mem_filter.mp mem).2
  exact sep y (mem_univ _) good x (mem_univ _) keep v (mem_univ _) on no

omit [Fintype V] in
theorem reverse (T : Finset V) :
    (edges left right).card ≤ 2 * Fintype.card X * (failures left right T).card := by
  classical
  let F := failures left right T
  have inc : edges left right ⊆ (F ×ˢ univ) ∪ (univ ×ˢ F) := by
    rintro ⟨x,y⟩ mem
    obtain ⟨v,yes,no⟩ := (edge_iff left right).mp mem
    by_cases on : v ∈ T
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨mem_univ _,(fail_iff left right).mpr
        (fun ok ↦ (ok v).2 no on)⟩))
    exact mem_union.mpr (.inl (mem_product.mpr ⟨(fail_iff left right).mpr
      (fun ok ↦ on ((ok v).1 yes)),mem_univ _⟩))
  refine (card_le_card inc).trans ((card_union_le _ _).trans_eq ?_)
  rw [card_product,card_product,card_univ]
  unfold F
  ring

end Biclique

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
