module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open Finset

namespace Biclique

variable {X V : Type}

variable (left right : V → X → Prop)

def Recorded (s : Finset V) (U : Finset X) (edges : Finset (X × X)) :=
  ∀ v ∈ s, ∀ x ∈ U, ∀ y ∈ U, left v x → right v y → (x,y) ∈ edges

def Separated (s : Finset V) (U : Finset X) (D : Finset X) :=
  ∀ x ∈ U, x ∉ D → ∀ y ∈ U, y ∉ D → ∀ v ∈ s, left v x → ¬ right v y

theorem prune {s : Finset V} {U : Finset X} {edges : Finset (X × X)}
    (all : Recorded left right s U edges) :
    ∃ D ⊆ U, D.card^2 ≤ s.card * edges.card ∧ Separated left right s U D := by
  classical
  induction s using Finset.induction_on generalizing U edges with
  | empty => exact ⟨∅,empty_subset _,by simp,fun _ _ _ _ _ _ _ v ↦ (notMem_empty _ v).elim⟩
  | @insert v s fresh ih =>
    let A := U.filter (left v)
    let B := U.filter (right v)
    have sub : A ×ˢ B ⊆ edges := by
      rintro ⟨x,y⟩ mem
      obtain ⟨l,r⟩ := mem_product.mp mem
      exact all v (mem_insert_self ..) x (mem_filter.mp l).1 y (mem_filter.mp r).1
        (mem_filter.mp l).2 (mem_filter.mp r).2
    obtain ⟨D,choice,small⟩ := discard A B
    have inc : D ⊆ U := choice.elim (fun e ↦ e ▸ filter_subset _ _) (fun e ↦ e ▸ filter_subset _ _)
    have off {x y : X} (hx : x ∉ D) (hy : y ∉ D) : (x,y) ∉ A ×ˢ B := by
      intro mem
      obtain ⟨l,r⟩ := mem_product.mp mem
      exact choice.elim (fun e ↦ hx (e.symm ▸ l)) (fun e ↦ hy (e.symm ▸ r))
    have rest : Recorded left right s (U \ D) (edges \ (A ×ˢ B)) := by
      intro w hw x hx y hy yes no
      obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
      obtain ⟨my,ny⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨all w (mem_insert_of_mem hw) x mx y my yes no,off nx ny⟩
    obtain ⟨E,subE,le,sep⟩ := ih rest
    refine ⟨D ∪ E,union_subset inc (subE.trans sdiff_subset),?_,?_⟩
    · have h := combine small le
      rw [add_comm (A ×ˢ B).card,card_sdiff_add_card_eq_card sub] at h
      rw [card_insert_of_notMem fresh]
      exact (Nat.pow_le_pow_left (card_union_le D E) 2).trans h
    intro x mx nx y my ny w hw yes no
    obtain ⟨dx,ex⟩ := notMem_union.mp nx
    obtain ⟨dy,ey⟩ := notMem_union.mp ny
    rcases mem_insert.mp hw with rfl|wmem
    · exact off dx dy (mem_product.mpr ⟨mem_filter.mpr ⟨mx,yes⟩,mem_filter.mpr ⟨my,no⟩⟩)
    exact sep x (mem_sdiff.mpr ⟨mx,dx⟩) ex y (mem_sdiff.mpr ⟨my,dy⟩) ey w wmem yes no

end Biclique

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
