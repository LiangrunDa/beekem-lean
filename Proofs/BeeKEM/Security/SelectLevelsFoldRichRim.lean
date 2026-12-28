module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichBorder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Frequent

variable [DecidableEq V] {C : X → Finset V} {S T U : Finset V} {l : Nat}

variable [Fintype V]

noncomputable def many (C : X → Finset V) (A : Finset X) (e : Nat) :
    Finset (Finset V) := by
  classical
  exact univ.filter (Rich C A e)

theorem mem_many : S ∈ many C A e ↔ Rich C A e S := by
  classical
  simp only [many,mem_filter,mem_univ,true_and]

theorem many_zero (C : X → Finset V) (A : Finset X) :
    many C A 0 = (A.image C).shatterer := by
  ext
  rw [mem_many,zero_iff,mem_shatterer]

def rim (W : Finset (Finset V)) :=
  (insert ∅ ((W ×ˢ (univ : Finset V)).image fun a ↦ insert a.2 a.1)) \ W

theorem rim_le (W : Finset (Finset V)) :
    (rim W).card ≤ W.card * Fintype.card V + 1 := by
  refine (card_le_card sdiff_subset).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
  exact card_image_le.trans_eq (by rw [card_product,card_univ])

theorem meets (out : S ∉ many C A e) : ∃ T ∈ rim (many C A e), T ⊆ S := by
  obtain ⟨T,sub,no,add⟩ := first (mt mem_many.mpr out)
  refine ⟨T,mem_sdiff.mpr ⟨?_,mt mem_many.mp no⟩,sub⟩
  rcases add with rfl|⟨U,yes,v,rfl⟩
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_image.mpr
    ⟨(U,v),mem_product.mpr ⟨mem_many.mpr yes,mem_univ _⟩,rfl⟩)

theorem trim [DecidableEq X] (C : X → Finset V) (A : Finset X) (e : Nat) :
    ∃ B : Finset X, B ⊆ A ∧
      B.card ≤ ((many C A e).card * Fintype.card V + 1) * e ∧
      ((A \ B).image C).card ≤ (many C A e).card := by
  have low : ∀ S ∈ rim (many C A e), ¬Rich C A e S :=
    fun _ m ↦ mt mem_many.mpr (mem_sdiff.mp m).2
  obtain ⟨B,sub,le,size⟩ := prune (fun _ ↦ e) low (fun _ ↦ meets)
  rw [sum_const,smul_eq_mul] at le
  exact ⟨B,sub,le.trans (Nat.mul_le_mul_right _ (rim_le _)),size⟩

end Frequent

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
