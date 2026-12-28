module

public import Proofs.BeeKEMVariants.D1.Index.TreeLinks

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree.Links

variable {K I : Type} [LinearOrder K] {slot : K → I} {prev : I} {xs : List K}
  {f : Table K I} {x : K} {t : Tree K}

def prior (slot : K → I) (x : K) (prev : I) : List K → I
  | [] => prev
  | k :: xs => if k < x then prior slot x (slot k) xs else prev

theorem prior_mem (slot : K → I) (x : K) (prev : I) (xs : List K) :
    prior slot x prev xs ∈ prev :: xs.map slot := by
  induction xs generalizing prev with
  | nil => exact List.mem_cons_self ..
  | cons k xs ih =>
    rw [prior]
    split
    · exact List.mem_cons_of_mem _ (ih _)
    · exact List.mem_cons_self ..

theorem prior_stop (slot : K → I) {k : K} (ge : ¬ k < x) (prev : I) (xs ys : List K) :
    prior slot x prev (xs ++ k :: ys) = prior slot x prev xs := by
  induction xs generalizing prev with
  | nil => exact ite_eq_right ge
  | cons a xs ih =>
    simp only [List.cons_append, prior]
    split
    · exact ih _
    · rfl

theorem prior_pass (slot : K → I) {k : K} (lt : k < x) (prev : I) (ys : List K)
    (small : ∀ a ∈ xs, a < k) :
    prior slot x prev (xs ++ k :: ys) = prior slot x (slot k) ys := by
  induction xs generalizing prev with
  | nil => exact ite_eq_left lt
  | cons a xs ih =>
    rw [List.cons_append, prior, ite_eq_left ((small _ (List.mem_cons_self ..)).trans lt)]
    exact ih _ fun b hb ↦ small b (List.mem_cons_of_mem _ hb)

def seek (slot : K → I) (x : K) (prev : I) : Tree K → I × Nat
  | .leaf => (prev, 1)
  | .inner _ k _ l r =>
    if k < x then
      let d := seek slot x (slot k) r
      (d.1, d.2 + 1)
    else
      let d := seek slot x prev l
      (d.1, d.2 + 1)

theorem seek_spec (slot : K → I) (x : K) (prev : I) (ord : (keys t).Pairwise (· < ·)) :
    (seek slot x prev t).1 = prior slot x prev (keys t) ∧
      (seek slot x prev t).2 ≤ height t + 1 := by
  induction t generalizing prev with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n k v l r left right =>
    rw [keys_node, List.pairwise_append] at ord
    rw [seek, keys_node, height]
    split
    · rename_i lt
      have small : ∀ a ∈ keys l, a < k :=
        fun a ha ↦ ord.2.2 a ha k (List.mem_cons_self ..)
      have ih := right (slot k) (List.pairwise_cons.mp ord.2.1).2
      rw [prior_pass slot lt prev _ small]
      dsimp only
      exact ⟨ih.1, by omega⟩
    · rename_i ge
      have ih := left prev ord.1
      rw [prior_stop slot ge]
      dsimp only
      exact ⟨ih.1, by omega⟩

theorem seek_cost (slot : K → I) (x : K) (prev : I) (h : Valid t) :
    (seek slot x prev t).2 ≤ levels t.size :=
  (seek_spec slot x prev h.order).2.trans (height_log h.bal)

section Edit

variable [DecidableEq I]

theorem linkIn_sorted (path : Follows slot f prev xs) (old : Unique slot prev xs)
    (new : Unique slot prev (xs.orderedInsert (· ≤ ·) x)) :
    Follows slot (linkIn slot f (prior slot x prev xs) x) prev (xs.orderedInsert (· ≤ ·) x) := by
  induction xs generalizing prev with
  | nil =>
    rw [List.orderedInsert_nil] at new ⊢
    exact linkIn_path path new
  | cons k xs ih =>
    rw [List.orderedInsert_cons] at new ⊢
    rw [prior]
    by_cases ge : x ≤ k
    · rw [ite_eq_left ge] at new ⊢
      rw [ite_eq_right (not_lt_of_ge ge)]
      exact linkIn_path path new
    · rw [ite_eq_right ge] at new ⊢
      rw [ite_eq_left (lt_of_not_ge ge)]
      refine ⟨?_, ih path.2 old.tail new.tail⟩
      have diff : prev ≠ prior slot x (slot k) xs := by
        intro eq
        exact old.fresh (eq.symm ▸ prior_mem slot x (slot k) xs)
      have ne : prev ≠ slot x := by
        intro eq
        apply new.fresh
        rw [eq, List.mem_map]
        exact ⟨x, List.mem_cons_of_mem _ ((List.mem_orderedInsert _).mpr (.inl rfl)), rfl⟩
      rw [linkIn, Function.update_of_ne diff, Function.update_of_ne ne]
      exact path.1

theorem unlink_sorted (path : Follows slot f prev xs) (old : Unique slot prev xs)
    (order : xs.Pairwise (· < ·)) (mem : x ∈ xs) :
    Follows slot (unlink slot f (prior slot x prev xs) x) prev (xs.erase x) := by
  induction xs generalizing prev with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons k xs ih =>
    rw [prior]
    by_cases eq : x = k
    · subst k
      rw [ite_eq_right (lt_irrefl _), List.erase_cons_head]
      exact unlink_path path old
    · have inside := (List.mem_cons.mp mem).resolve_left eq
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
      rw [ite_eq_left (first _ inside), List.erase_cons, ite_eq_right (by simp [Ne.symm eq])]
      refine ⟨?_, ih path.2 old.tail rest inside⟩
      have diff : prev ≠ prior slot x (slot k) xs := by
        intro e
        exact old.fresh (e.symm ▸ prior_mem slot x (slot k) xs)
      rw [unlink, Function.update_of_ne diff]
      exact path.1

end Edit

end BeeKEMVariants.Dynamic.RosterTree.Links
