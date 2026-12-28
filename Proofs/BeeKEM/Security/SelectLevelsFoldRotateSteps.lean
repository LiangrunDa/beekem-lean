module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotatePath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

namespace Rotation

variable {r t : Nat}

variable {y : Fin (2*s) → Row I n}

theorem enough (ok : 2*count (bad p a n) y < 2*s)
    (use : ∀ j, y j ∉ bad p a n → j.val ≠ r →
      (a : ℤ)*|signed n r t j.val (matrix p y j)| ≤ 4*n) :
    test a n r t (matrix p y) := by
  classical
  let C := univ.filter fun j ↦ y j ∈ bad p a n
  let A := univ.filter fun j ↦ (a : ℤ)*|signed n r t j.val (matrix p y j)| ≤ 4*n
  let B := univ.filter fun j : Fin (2*s) ↦ j.val = r
  have one : B.card ≤ 1 :=
    card_le_one.mpr fun _ h _ m ↦ Fin.ext ((mem_filter.mp h).2.trans (mem_filter.mp m).2.symm)
  have cover : univ ⊆ C ∪ (A ∪ B) := by
    intro j h
    rcases em (y j ∈ bad p a n) with no|good
    · exact mem_union_left _ (mem_filter.mpr ⟨h,no⟩)
    apply mem_union_right
    rcases eq_or_ne j.val r with eq|ne
    · exact mem_union_right _ (mem_filter.mpr ⟨h,eq⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,use j good ne⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  have ab := card_union_le A B
  rw [card_univ,Fintype.card_fin] at le
  rw [count_eq] at ok
  change 2*C.card < 2*s at ok
  change 2*s ≤ 2*A.card
  omega

theorem all_steps (pos : 0 < Fintype.card I) (hn : 0 < n)
    (ok : 2*count (bad p a n) y < 2*s)
    (low : a*distance p ≤ Fintype.card I) (r t : Nat) :
    test a n r t (matrix p y) := by
  apply enough ok
  intro j near ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [final_row _ _ _ lt]
    exact (minus pos near).trans (by omega)
  rw [initial _ _ _ (fun i ↦ by unfold weight; split <;> omega)]
  exact plus pos hn near low

theorem end_step (pos : 0 < Fintype.card I) (ok : 2*count (bad p a n) y < 2*s) :
    test a n (2*s) 0 (matrix p y) := by
  refine enough ok fun j near _ ↦ ?_
  rw [final_row _ _ _ j.isLt]
  exact (minus pos near).trans (by omega)

theorem start_step (hn : 0 < n) (ok : 2*count (bad p a n) y < 2*s)
    (pass : test a n 0 0 (matrix p y)) :
    a*distance p ≤ 3*Fintype.card I := by
  classical
  by_contra no
  apply ok.not_ge
  rw [count_eq]
  refine pass.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra near
  have low := (mem_filter.mp h).2
  rw [initial _ _ _ (fun _ ↦ by simp [weight])] at low
  exact no (back hn near low)

end Rotation

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
