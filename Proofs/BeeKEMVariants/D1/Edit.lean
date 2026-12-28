module

public import Proofs.BeeKEMVariants.D1.Origin

@[expose] public section

namespace BeeKEMVariants.Dynamic.Heap

variable {α : Type} {n v : ℕ} {t : Layout α}

def rotate (t : Layout α) (n v : ℕ) (e : α) (nm : ℕ → α) : Layout α :=
  build n (Function.update t v (.leaf e)) (path v) nm

def growBase (t : Layout α) (n : ℕ) (e : α) : Layout α :=
  Function.update (Function.update t (2*n) (t n)) (2*n+1) (.leaf e)

def grow (t : Layout α) (n : ℕ) (e : α) (nm : ℕ → α) : Layout α :=
  build (n+1) (growBase t n e) (addPath n) nm

def shrinkBase (t : Layout α) (n v : ℕ) : Layout α :=
  let swapped := Function.update t v (t (2*n-1))
  Function.update swapped (n-1) (swapped (2*n-2))

def shrink (t : Layout α) (n v : ℕ) (nm : ℕ → α) : Layout α :=
  build (n-1) (shrinkBase t n v) (removePath n v) nm

variable (nm : ℕ → α) (e : α)

theorem Wired.rotate (old : Wired n t) (hv : v ∈ leaves n) :
    Wired n (Heap.rotate t n v e nm) := by
  apply wired_of_reuse nm old
  intro i hi keep
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have ne : i ≠ v := (lt.trans_le (Finset.mem_Ico.mp hv).1).ne
  refine ⟨hi,Function.update_of_ne ne _ _,?_⟩
  intro j hj
  obtain ⟨nj,ok⟩ := path_closure pos hj keep
  exact ⟨ok,Function.update_of_ne nj _ _⟩

theorem Wired.grow (old : Wired n t) : Wired (n+1) (Heap.grow t n e nm) := by
  apply wired_of_reuse nm old
  intro i hi keep
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have lt' : i < n := by
    by_contra! h
    obtain rfl : i = n := by omega
    exact keep (add_one pos).1
  refine ⟨Finset.mem_Ico.mpr ⟨pos,lt'⟩,?_,?_⟩
  · simp [growBase, show i ≠ 2*n+1 by omega, show i ≠ 2*n by omega]
  intro j hj
  have nj : j < 2*n := by omega
  exact ⟨(path_closure pos hj keep).2, by
    simp [growBase, show j ≠ 2*n+1 by omega, nj.ne]⟩

theorem Wired.shrink (old : Wired n t) (hv : v ∈ leaves n) :
    Wired (n-1) (Heap.shrink t n v nm) := by
  apply wired_of_reuse nm old
  intro i hi keep
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have ne : i ≠ v := (lt.trans_le ((Nat.sub_le _ _).trans (Finset.mem_Ico.mp hv).1)).ne
  refine ⟨Finset.mem_Ico.mpr ⟨pos,by omega⟩,by simp [shrinkBase,lt.ne,ne],?_⟩
  intro j hj
  obtain ⟨⟨nv,pv⟩,⟨nl,pl⟩⟩ := remove_closure hi hj keep
  exact ⟨by simp [removePath,pv,pl],by simp [shrinkBase,nl,nv]⟩

end BeeKEMVariants.Dynamic.Heap
