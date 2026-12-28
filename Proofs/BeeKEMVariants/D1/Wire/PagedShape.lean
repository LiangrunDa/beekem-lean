module

public import Proofs.BeeKEMVariants.D1.Wire.Engine

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {M Q i j k v n : ℕ} {d : Finset ℕ}

def Shape (d : Finset ℕ) :=
  (∀ i ∈ d, path i ⊆ d) ∧
    ((∀ i ∈ d, i ≤ d.card) ∨ ∃ a b, d ⊆ path a ∪ path b)

theorem ancestors (hit : i ∈ path v) : path i ⊆ path v := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases large : 2 ≤ i
    · have more := path_parent hit large
      rw [parent_step large]
      exact Finset.insert_subset more (ih (i/2) (by omega) more)
    rw [path]
    simp [large]

theorem deeper (hit : i ∈ path v) : i.log2 < v.log2 := by
  have sub := ancestors hit
  have extra : insert i (path i) ⊆ path v := Finset.insert_subset hit sub
  have none : i ∉ path i := fun h ↦ (path_lt h).2.false
  have n := Finset.card_le_card extra
  rw [Finset.card_insert_of_notMem none,Heap.length,Heap.length] at n
  simpa only [Nat.log2_eq_log_two] using (Nat.lt_of_succ_le n)

theorem one_level (a : i ∈ path v) (b : j ∈ path v) (eq : i.log2 = j.log2) : i = j := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    have h := path_lt a
    rw [parent_step (show 2 ≤ v by omega)] at a b
    rcases Finset.mem_insert.mp a with rfl|a <;> rcases Finset.mem_insert.mp b with rfl|b
    · rfl
    · have := deeper b
      omega
    · have := deeper a
      omega
    exact ih (v/2) (by omega) a b

theorem Shape.depth (shape : Shape d) (hit : i ∈ d) : i.log2 < d.card := by
  have sub := Finset.insert_subset hit (shape.1 _ hit)
  have none : i ∉ path i := fun h ↦ (path_lt h).2.false
  have n := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem none,Heap.length] at n
  simpa only [Nat.log2_eq_log_two] using (Nat.lt_of_succ_le n)

theorem Shape.two (shape : Shape d) (a : i ∈ d) (b : j ∈ d) (c : k ∈ d)
    (big : d.card < i) (eq : i.log2 = j.log2) (same : i.log2 = k.log2) :
    i = j ∨ i = k ∨ j = k := by
  rcases shape.2 with all|⟨_,_,sub⟩
  · have := all i a
    omega
  have last := eq.symm.trans same
  rcases Finset.mem_union.mp (sub a) with u|u <;>
    rcases Finset.mem_union.mp (sub b) with v|v <;>
    rcases Finset.mem_union.mp (sub c) with w|w <;>
    first | exact .inl (one_level u v eq) | exact .inr (.inl (one_level u w same))
          | exact .inr (.inr (one_level v w last))

theorem full (n : ℕ) : Shape (parents n) := by
  refine ⟨fun i hi ↦ path_parents ?_,.inl ?_⟩
  · have h := (Finset.mem_Ico.mp hi).2
    omega
  intro i hi
  rw [Heap.rebuild]
  have h := (Finset.mem_Ico.mp hi).2
  omega

theorem single (v : ℕ) : Shape (path v) :=
  ⟨fun _ h ↦ ancestors h, .inr ⟨v,v,Finset.subset_union_left⟩⟩

theorem remove (n v : ℕ) : Shape (removePath n v) := by
  refine ⟨?_,.inr ⟨v,n-1,Finset.inter_subset_left⟩⟩
  intro i hi j hj
  obtain ⟨old,inside⟩ := Finset.mem_inter.mp hi
  refine Finset.mem_inter.mpr ⟨?_,path_parents ?_ hj⟩
  · rcases Finset.mem_union.mp old with a|b
    · exact Finset.mem_union_left _ (ancestors a hj)
    exact Finset.mem_union_right _ (ancestors b hj)
  have := (Finset.mem_Ico.mp inside).2
  omega

theorem shape_edit (q : Fin Q) (i : ℕ) (v : Version Q M) (c : Change) :
    Shape (edit q i v c).dirty := by
  cases c with
  | keep =>
    change Shape ∅
    exact ⟨by simp,.inl (by simp)⟩
  | grow => exact single _
  | replace _ => exact single _
  | shrink _ => exact remove _ _

theorem shape_pub {α β γ A : Type} (tr : Trace Q M α β γ A) {q : Fin Q}
    {a : Variants.C1.Event (Fin M)} (pub : tr.Posted q a) : Shape (tr.frame q).dirty := by
  unfold Trace.Posted at pub
  rw [Trace.frame,Index.work,pub]
  change Shape (Stage.publish _ _ _ _).dirty
  rw [Stage.publish]
  split
  · exact shape_edit ..
  exact full _

end BeeKEMVariants.Dynamic.D1Wire.Paged
