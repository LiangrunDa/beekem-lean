module

public import Proofs.BeeKEMVariants.D1.Index.TreeBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Std.DTreeMap.Internal

variable {K : Type}

abbrev Pivot (K : Type) := Impl.RawView K (fun _ ↦ Unit)

def first (k : K) (l r : Tree K) : Pivot K × Nat :=
  match l with
  | .leaf => (⟨k, (), r⟩, 1)
  | .inner _ x _ a b =>
    let d := first x a b
    (⟨d.1.k, (), Impl.balanceR! k () d.1.tree r⟩, d.2 + 1)

def finalKey (k : K) (l r : Tree K) : Pivot K × Nat :=
  match r with
  | .leaf => (⟨k, (), l⟩, 1)
  | .inner _ x _ a b =>
    let d := finalKey x a b
    (⟨d.1.k, (), Impl.balanceL! k () l d.1.tree⟩, d.2 + 1)

theorem first_spec (k : K) (l r : Tree K) :
    (first k l r).1 = Impl.minView! k () l r ∧ (first k l r).2 ≤ height l + 1 := by
  induction l generalizing k r with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n x v a b ih _ =>
    obtain ⟨eq, cost⟩ := ih x b
    simp only [first, Impl.minView!, eq, height]
    exact ⟨trivial, by omega⟩

theorem finalKey_spec (k : K) (l r : Tree K) :
    (finalKey k l r).1 = Impl.maxView! k () l r ∧ (finalKey k l r).2 ≤ height r + 1 := by
  induction r generalizing k l with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n x v a b _ ih =>
    obtain ⟨eq, cost⟩ := ih x a
    simp only [finalKey, Impl.maxView!, eq, height]
    exact ⟨trivial, by omega⟩

def splice (l r : Tree K) : Tree K × Nat :=
  match l, r with
  | .leaf, _ => (r, 0)
  | .inner .., .leaf => (l, 0)
  | .inner m x _ a b, .inner n y _ c d =>
    if m < n then
      let out := first y c d
      (Impl.balanceL! out.1.k () l out.1.tree, out.2)
    else
      let out := finalKey x a b
      (Impl.balanceR! out.1.k () out.1.tree r, out.2)

theorem splice_spec (l r : Tree K) :
    (splice l r).1 = Impl.glue! l r ∧ (splice l r).2 ≤ max (height l) (height r) := by
  cases l with
  | leaf => exact ⟨rfl, Nat.zero_le _⟩
  | inner m x v a b =>
    cases r with
    | leaf => exact ⟨rfl, Nat.zero_le _⟩
    | inner n y w c d =>
      obtain ⟨eq₁, cost₁⟩ := first_spec y c d
      obtain ⟨eq₂, cost₂⟩ := finalKey_spec x a b
      simp only [splice, Impl.glue!, height]
      split
      · simp only [eq₁]
        exact ⟨trivial, by omega⟩
      · simp only [eq₂]
        exact ⟨trivial, by omega⟩

section Order

variable [LinearOrder K]

def add (x : K) : Tree K → Tree K × Nat
  | .leaf => (.inner 1 x () .leaf .leaf, 1)
  | .inner n k _ l r =>
    match compare x k with
    | .lt =>
      let out := add x l
      (Impl.balanceL! k () out.1 r, out.2 + 1)
    | .gt =>
      let out := add x r
      (Impl.balanceR! k () l out.1, out.2 + 1)
    | .eq => (.inner n x () l r, 1)

def dropKey (x : K) : Tree K → Tree K × Nat
  | .leaf => (.leaf, 1)
  | .inner _ k _ l r =>
    match compare x k with
    | .lt =>
      let out := dropKey x l
      (Impl.balanceR! k () out.1 r, out.2 + 1)
    | .gt =>
      let out := dropKey x r
      (Impl.balanceL! k () l out.1, out.2 + 1)
    | .eq =>
      let out := splice l r
      (out.1, out.2 + 1)

def search (x : K) : Tree K → Bool × Nat
  | .leaf => (false, 1)
  | .inner _ k _ l r =>
    match compare x k with
    | .lt =>
      let out := search x l
      (out.1, out.2 + 1)
    | .gt =>
      let out := search x r
      (out.1, out.2 + 1)
    | .eq => (true, 1)

theorem add_spec (x : K) (t : Tree K) :
    (add x t).1 = Impl.insert! x () t ∧ (add x t).2 ≤ height t + 1 := by
  induction t with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n k v l r left right =>
    cases v
    cases ord : compare x k <;>
      simp only [add, Impl.insert!, height, ord, left.1, right.1, true_and] <;> omega

theorem drop_spec (x : K) (t : Tree K) :
    (dropKey x t).1 = Impl.erase! x t ∧ (dropKey x t).2 ≤ height t + 1 := by
  induction t with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n k v l r left right =>
    cases v
    have center := splice_spec l r
    cases ord : compare x k <;>
      simp only [dropKey, Impl.erase!, height, ord, left.1, right.1, center.1, true_and] <;> omega

theorem search_spec (x : K) (t : Tree K) :
    (search x t).1 = Impl.contains x t ∧ (search x t).2 ≤ height t + 1 := by
  induction t with
  | leaf => exact ⟨rfl, Nat.le_refl _⟩
  | inner n k v l r left right =>
    cases ord : compare x k <;>
      simp only [search, Impl.contains, height, ord, left.1, right.1, true_and] <;> omega

variable {t : Tree K}

theorem add_valid (h : Valid t) (x : K) :
    Valid (add x t).1 ∧ (add x t).2 ≤ levels t.size ∧
    (∀ y, y ∈ keys (add x t).1 ↔ y = x ∨ y ∈ keys t) := by
  rw [(add_spec x t).1]
  exact ⟨insert_valid h x, (add_spec x t).2.trans (height_log h.bal), insert_keys h x⟩

theorem drop_valid (h : Valid t) (x : K) :
    Valid (dropKey x t).1 ∧ (dropKey x t).2 ≤ levels t.size ∧
    keys (dropKey x t).1 = (keys t).erase x := by
  rw [(drop_spec x t).1]
  exact ⟨erase_valid h x, (drop_spec x t).2.trans (height_log h.bal), erase_keys h x⟩

theorem search_valid (h : Valid t) (x : K) :
    ((search x t).1 = true ↔ x ∈ keys t) ∧ (search x t).2 ≤ levels t.size := by
  refine ⟨?_, (search_spec x t).2.trans (height_log h.bal)⟩
  rw [(search_spec x t).1, keys_std, Impl.mem_keys h.wf]
  rfl

end Order

end BeeKEMVariants.Dynamic.RosterTree
