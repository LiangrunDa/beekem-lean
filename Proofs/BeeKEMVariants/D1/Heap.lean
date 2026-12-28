module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace BeeKEMVariants.Dynamic.Heap

def path (v : ℕ) : Finset ℕ :=
  if _ : 2 ≤ v then insert (v / 2) (path (v / 2)) else ∅
termination_by v
decreasing_by omega

theorem path_lt {v i : ℕ} (hi : i ∈ path v) : 0 < i ∧ i < v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [path] at hi
    split at hi
    · rcases Finset.mem_insert.mp hi with rfl | mem
      · omega
      obtain ⟨_,_⟩ := ih _ (show v/2 < v by omega) mem
      omega
    simp at hi

theorem length (v : ℕ) : (path v).card = Nat.log 2 v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [path]
    split
    · rename_i h
      have fresh : v / 2 ∉ path (v / 2) := fun h ↦ (path_lt h).2.false
      rw [Finset.card_insert_of_notMem fresh, Nat.log_of_one_lt_of_le (by decide) h,
        ih _ (show v/2 < v by omega)]
    rw [Finset.card_empty, Nat.log_of_lt (by omega)]

theorem depth {n v : ℕ} (hv : v < 2*n) : (path v).card ≤ Nat.clog 2 n := by
  rw [length]
  have le := Nat.le_pow_clog (b := 2) (by decide) n
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _)
  rw [pow_succ]
  omega

def parents (n : ℕ) := Finset.Ico 1 n

@[simp] theorem rebuild (n : ℕ) : (parents n).card = n - 1 := by
  simp [parents]

theorem path_parents {n v : ℕ} (hv : v < 2*n) : path v ⊆ parents n := by
  intro j hj
  rw [parents, Finset.mem_Ico]
  have pos := path_lt hj
  rw [path] at hj
  split at hj
  · rcases Finset.mem_insert.mp hj with rfl | older
    · omega
    have lt := (path_lt older).2
    omega
  simp at hj

def addPath (n : ℕ) := path (2*n+1)

theorem add_cost (n : ℕ) :
    (addPath n).card ≤ Nat.clog 2 (n+1) :=
  depth (by omega : 2*n+1 < 2*(n+1))

theorem parent_step {v : ℕ} (hv : 2 ≤ v) : path v = insert (v/2) (path (v/2)) := by
  rw [path]
  split
  · rfl
  omega

theorem add_one {n : ℕ} (hn : 0 < n) :
    n ∈ addPath n ∧ path (2*n) = addPath n := by
  rw [addPath, parent_step (v := 2*n+1) (by omega), parent_step (v := 2*n) (by omega),
    show (2*n+1)/2 = n by omega, show (2*n)/2 = n by omega]
  exact ⟨Finset.mem_insert_self .., rfl⟩

def removePath (n v : ℕ) :=
  (path v ∪ path (n-1)) ∩ parents (n-1)

theorem remove_cost {n v : ℕ} (hv : v < 2*n) :
    (removePath n v).card ≤ 2 * Nat.clog 2 n := by
  rw [Nat.two_mul]
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (depth hv)
      (depth (by omega : n-1 < 2*n))))

theorem path_parent {i v : ℕ} (hi : i ∈ path v) (large : 2 ≤ i) :
    i / 2 ∈ path v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h : 2 ≤ v
    · rw [parent_step h] at hi ⊢
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hi with rfl | mem
      · rw [parent_step large]
        exact Finset.mem_insert_self ..
      exact ih _ (by omega) mem
    rw [path] at hi
    simp [h] at hi

theorem repair {v i j : ℕ} (hj : j = 2*i ∨ j = 2*i+1)
    (hi : 0 < i) (change : j = v ∨ j ∈ path v) :
    i ∈ path v := by
  have big : 2 ≤ j := by omega
  have div : j / 2 = i := by omega
  rw [← div]
  rcases change with rfl | h
  · rw [parent_step big]
    exact Finset.mem_insert_self ..
  exact path_parent h big

theorem path_closure {i j v : ℕ} (hi : 0 < i) (hj : j = 2*i ∨ j = 2*i+1)
    (stay : i ∉ path v) : j ≠ v ∧ j ∉ path v :=
  ⟨fun h ↦ stay (repair hj hi (.inl h)), fun h ↦ stay (repair hj hi (.inr h))⟩

theorem remove_closure {n v i j : ℕ} (hi : i ∈ parents (n-1))
    (hj : j = 2*i ∨ j = 2*i+1) (stay : i ∉ removePath n v) :
    (j ≠ v ∧ j ∉ path v) ∧ (j ≠ n-1 ∧ j ∉ path (n-1)) := by
  have pos := (Finset.mem_Ico.mp hi).1
  refine ⟨path_closure pos hj ?_, path_closure pos hj ?_⟩
  · exact fun h ↦ stay (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h,hi⟩)
  · exact fun h ↦ stay (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h,hi⟩)

end BeeKEMVariants.Dynamic.Heap
