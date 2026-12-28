module

public import Proofs.BeeKEMVariants.D1.Edit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Heap

variable {α : Type} {n v j : ℕ} {t : Layout α} (nm : ℕ → α) (e : α)

theorem rotate_leaf (hj : j ∈ leaves n) :
    rotate t n v e nm j = if j = v then .leaf e else t j := by
  unfold rotate
  rw [build_leaf nm (Finset.mem_Ico.mp hj).1]
  by_cases h : j = v <;> simp [h]

theorem grow_leaf (hj : j ∈ leaves (n+1)) :
    grow t n e nm j =
      if j = 2*n+1 then .leaf e else if j = 2*n then t n else t j := by
  unfold grow
  rw [build_leaf nm (Finset.mem_Ico.mp hj).1]
  simp only [growBase,Function.update_apply]

def beforeShrink (n v j : ℕ) :=
  let l := if j = n-1 then 2*n-2 else j
  if l = v then 2*n-1 else l

def afterShrink (n v j : ℕ) :=
  let l := if j = 2*n-1 then v else j
  if l = 2*n-2 then n-1 else l

theorem shrink_leaf (hj : j ∈ leaves (n-1)) :
    shrink t n v nm j = t (beforeShrink n v j) := by
  unfold shrink
  rw [build_leaf nm (Finset.mem_Ico.mp hj).1]
  simp only [shrinkBase, beforeShrink, Function.update_apply]
  split_ifs <;> simp_all

@[simp] theorem leaf_iff : j ∈ leaves n ↔ n ≤ j ∧ j < 2*n := Finset.mem_Ico

theorem beforeShrink_ok (hv : v ∈ leaves n) (hj : j ∈ leaves (n-1)) :
    beforeShrink n v j ∈ leaves n ∧ beforeShrink n v j ≠ v ∧
      afterShrink n v (beforeShrink n v j) = j := by
  simp only [leaf_iff, beforeShrink, afterShrink] at *
  split_ifs <;> omega

theorem afterShrink_ok (hv : v ∈ leaves n) (hj : j ∈ leaves n) (hne : j ≠ v) :
    afterShrink n v j ∈ leaves (n-1) ∧
      beforeShrink n v (afterShrink n v j) = j := by
  simp only [leaf_iff, beforeShrink, afterShrink] at *
  split_ifs <;> omega

def Present (t : Layout α) (n : ℕ) (e : α) : Prop :=
  ∃ j ∈ leaves n, (t j).dep e

def Outside (t : Layout α) (n v : ℕ) (e : α) : Prop :=
  ∃ j ∈ leaves n, j ≠ v ∧ (t j).dep e

variable {a : α}

theorem rotate_present (hv : v ∈ leaves n) :
    Present (rotate t n v e nm) n a ↔ a = e ∨ Outside t n v a := by
  constructor
  · rintro ⟨k,hk,h⟩
    rw [rotate_leaf nm e hk] at h
    split at h
    · exact .inl h
    · exact .inr ⟨k,hk,by assumption,h⟩
  rintro (rfl | ⟨k,hk,ne,d⟩)
  · exact ⟨v,hv, by rw [rotate_leaf nm a hv,ite_eq_left rfl]; exact rfl⟩
  · exact ⟨k,hk, by rw [rotate_leaf nm e hk,ite_eq_right ne]; exact d⟩

theorem shrink_present (hv : v ∈ leaves n) :
    Present (shrink t n v nm) (n-1) a ↔ Outside t n v a := by
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨hm,ne,_⟩ := beforeShrink_ok hv hk
    rw [shrink_leaf nm hk] at h
    exact ⟨_,hm,ne,h⟩
  rintro ⟨k,hk,ne,h⟩
  obtain ⟨hm,eq⟩ := afterShrink_ok hv hk ne
  exact ⟨_,hm, by rw [shrink_leaf nm hm,eq]; exact h⟩

theorem grow_present : Present (grow t n e nm) (n+1) a ↔ a = e ∨ Present t n a := by
  constructor
  · rintro ⟨k,hk,h⟩
    rw [grow_leaf nm e hk] at h
    rw [leaf_iff] at hk
    split at h
    · exact .inl h
    · right
      split at h
      · exact ⟨n,leaf_iff.mpr (by omega),h⟩
      · exact ⟨k,leaf_iff.mpr (by omega),h⟩
  rintro (rfl | ⟨k,hk,d⟩)
  · have hv : 2*n+1 ∈ leaves (n+1) := leaf_iff.mpr (by omega)
    refine ⟨_,hv,?_⟩
    rw [grow_leaf nm a hv,ite_eq_left rfl]
    exact rfl
  · rw [leaf_iff] at hk
    by_cases edge : k = n
    · have hn : 2*n ∈ leaves (n+1) := leaf_iff.mpr (by omega)
      exact ⟨_,hn,by rw [grow_leaf nm e hn,ite_eq_right (by omega),ite_eq_left rfl,← edge]; exact d⟩
    have hs : k ∈ leaves (n+1) := leaf_iff.mpr (by omega)
    exact ⟨_,hs,by rw [grow_leaf nm e hs,ite_eq_right (by omega),ite_eq_right (by omega)]; exact d⟩

end BeeKEMVariants.Dynamic.Heap
