module

public import Proofs.BeeKEMVariants.D1.Paths.PathEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap

variable {α : Type} {n v : ℕ} {t : Layout α} {nm : ℕ → α}

def contract (root : Node α) (n v : ℕ) (nm : ℕ → α) : Plan α :=
  if 2 ≤ n then
    let p := seek root (n-1)
    let last := branch p.here (2*n-1)
    let lifted := if v = 2*n-2 then last else branch p.here (2*n-2)
    let a := p.replace lifted
    if v < 2*(n-1) then
      let q := seek root v
      let b := q.replace last
      ⟨merge nm a b, 2, p.down + q.down, 0⟩
    else ⟨merge nm a a, 1, p.down, 0⟩
  else keep root

theorem last_parent (hn : 2 ≤ n) : n-1 ∈ parents n :=
  Finset.mem_Ico.mpr ⟨by omega,by omega⟩

theorem last_right (wired : Wired n t) (hn : 2 ≤ n) :
    branch (seek (t 1) (n-1)).here (2*n-1) = t (2*n-1) := by
  rw [seek_spec wired (by omega : 0 < n-1) (by omega)]
  exact branch_eq wired (last_parent hn) (.inr (by omega))

theorem last_left (wired : Wired n t) (hn : 2 ≤ n) :
    branch (seek (t 1) (n-1)).here (2*n-2) = t (2*n-2) := by
  rw [seek_spec wired (by omega : 0 < n-1) (by omega)]
  exact branch_eq wired (last_parent hn) (.inl (by omega))

theorem lifted_eq (hn : 2 ≤ n) (t : Layout α) (v : ℕ) (nm : ℕ → α) :
    shrink t n v nm (n-1) = if v = 2*n-2 then t (2*n-1) else t (2*n-2) := by
  have mem : n-1 ∈ leaves (n-1) := leaf_iff.mpr ⟨le_rfl,by omega⟩
  rw [shrink_leaf nm mem]
  dsimp only [beforeShrink]
  rw [ite_eq_left (rfl : n-1 = n-1)]
  by_cases h : v = 2*n-2
  · rw [ite_eq_left h.symm,ite_eq_left h]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h]

theorem displaced_eq (hv : v ∈ leaves n) (keep : v < 2*(n-1)) (t : Layout α)
    (nm : ℕ → α) : shrink t n v nm v = t (2*n-1) := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  have mem : v ∈ leaves (n-1) := leaf_iff.mpr ⟨by omega,keep⟩
  rw [shrink_leaf nm mem,beforeShrink,ite_eq_right (by omega : v ≠ n-1),ite_eq_left rfl]

theorem short_domain (hn : 2 ≤ n) (hv : v ∈ leaves n) (short : ¬ v < 2*(n-1)) :
    removePath n v = path (n-1) := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  have div : v/2 = n-1 := by omega
  have sub : path (n-1) ⊆ parents (n-1) := path_parents (by omega)
  ext i
  rw [removePath,parent_step (by omega : 2 ≤ v),div,Finset.mem_inter,Finset.mem_union,
    Finset.mem_insert]
  constructor
  · rintro ⟨(eq | inside) | inside,ok⟩
    · exact ((Finset.mem_Ico.mp ok).2.ne eq).elim
    · exact inside
    exact inside
  exact fun h ↦ ⟨.inr h,sub h⟩

theorem long_domain (inside : v < 2*(n-1)) :
    removePath n v = path (n-1) ∪ path v := by
  have sub : path (n-1) ⊆ parents (n-1) := path_parents (by omega)
  ext i
  rw [removePath,Finset.union_comm,Finset.mem_inter]
  exact and_iff_left_of_imp fun m ↦
    (Finset.mem_union.mp m).elim (fun h ↦ sub h) (fun h ↦ path_parents inside h)

theorem smaller : removePath n v ⊆ parents n := by
  intro i hi
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2
  exact Finset.mem_Ico.mpr ⟨lo,by omega⟩

theorem contract_correct (wired : Wired n t) (hv : v ∈ leaves n) (nm : ℕ → α) :
    Correct (contract (t 1) n v nm).out (shrink t n v nm) nm (removePath n v) := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  rw [contract]
  split
  · rename_i hn
    have hpos : 0 < n-1 := by omega
    have small : n-1 < 2*n := by omega
    have lifted := (lifted_eq hn t v nm).symm
    have loc := locate wired hpos small lifted
    have eq := seek_pos wired hpos small
      (if v = 2*n-2 then t (2*n-1) else t (2*n-2))
    dsimp only
    rw [last_left wired hn,last_right wired hn]
    split
    · rename_i keep
      have loc' := locate wired (by omega) hi (displaced_eq hv keep t nm).symm
      have eq' := seek_pos wired (by omega) hi (t (2*n-1))
      refine merge_build wired loc loc' ?_ smaller Finset.inter_subset_right
        (Finset.Subset.refl _) ?_
      · rw [eq,eq',long_domain keep]
      intro _ _ j _ ne ne' clean
      rw [eq] at ne
      rw [eq'] at ne'
      exact ⟨clean,by simp [shrinkBase,ne.symm,ne'.symm]⟩
    rename_i short
    refine merge_build wired loc loc ?_ smaller Finset.inter_subset_right
      (Finset.Subset.refl _) ?_
    · rw [eq,Finset.union_self,short_domain hn hv short]
    intro i hp j child ne _ clean
    rw [eq] at ne
    have lt := (Finset.mem_Ico.mp (Finset.mem_inter.mp hp).2).2
    exact ⟨clean,by simp [shrinkBase,ne.symm,show j ≠ v by omega]⟩
  have en : n = 1 := by omega
  have ev : v = 1 := by omega
  subst n v
  have hd : removePath 1 1 = ∅ := by simp [removePath,parents]
  have he : shrink t 1 1 nm 1 = t 1 := by
    rw [shrink,build_leaf nm (by decide)]
    simp [shrinkBase]
  have ok := empty (shrink t 1 1 nm) nm
  rw [he] at ok
  rw [hd]
  exact ok

theorem contract_bound (wired : Wired n t) (hv : v ∈ leaves n) (nm : ℕ → α) :
    (contract (t 1) n v nm).Bounded n := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  unfold contract
  split
  · have a := seek_cost wired (v := n-1) (by omega) (by omega)
    have b := seek_cost wired (by omega) hi
    dsimp only
    split
    · exact ⟨le_rfl,(Nat.add_le_add a b).trans_eq (Nat.two_mul _).symm,Nat.zero_le _⟩
    exact ⟨Nat.le_succ _,a.trans (by omega),Nat.zero_le _⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem two_left (w : Wired 2 t) (nm : ℕ → α) :
    (contract (t 1) 2 2 nm).out = ⟨t 3,[],0⟩ := by
  rw [contract,ite_eq_left (by decide)]
  dsimp only
  rw [last_right w (by decide)]
  rw [ite_eq_right (by decide : ¬ 2 < 2*(2-1)),ite_eq_left (by decide : 2 = 2*2-2),
    seek,dite_eq_right (by decide : ¬ 2 ≤ 2-1)]
  rw [merge,dite_eq_left (by simp [top,Cursor.replace])]
  rfl

theorem two_right (w : Wired 2 t) (nm : ℕ → α) :
    (contract (t 1) 2 3 nm).out = ⟨t 2,[],0⟩ := by
  rw [contract,ite_eq_left (by decide)]
  dsimp only
  rw [last_left w (by decide)]
  rw [ite_eq_right (by decide : ¬ 3 < 2*(2-1)),ite_eq_right (by decide : ¬ 3 = 2*2-2),
    seek,dite_eq_right (by decide : ¬ 2 ≤ 2-1)]
  rw [merge,dite_eq_left (by simp [top,Cursor.replace])]
  rfl

end BeeKEMVariants.Dynamic.D1Path
