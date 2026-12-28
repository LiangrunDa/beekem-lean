module

public import Proofs.BeeKEMVariants.D1.Paths.PathMerge

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap

variable {α : Type} {n m i j v : ℕ} {t base : Layout α} {nm : ℕ → α}
  {D E : Finset ℕ} {e : α}

structure Plan (α : Type) where
  out : Output α
  probes : ℕ
  down : ℕ
  fresh : ℕ

def Plan.Bounded (p : Plan α) (n : ℕ) : Prop :=
  p.probes ≤ 2 ∧ p.down ≤ 2 * Nat.clog 2 n ∧ p.fresh ≤ 1

def keep (root : Node α) : Plan α := ⟨⟨root,[],0⟩,0,0,0⟩

def change (root : Node α) (v : ℕ) (e : α) (nm : ℕ → α) : Plan α :=
  let p := seek root v
  let a := p.replace (.leaf e)
  ⟨merge nm a a, 1, p.down, 1⟩

def extend (root : Node α) (n : ℕ) (e : α) (nm : ℕ → α) : Plan α :=
  if n = 0 then ⟨⟨.leaf e,[],0⟩,0,0,1⟩ else
    let p := seek root n
    let y := Node.fork (nm n) p.here (.leaf e)
    let a := p.replace y
    ⟨(merge nm a a).prepend n y, 1, p.down, 1⟩

theorem fork_eq (i : ℕ) (hi : i ∈ parents m) (d : i ∈ D) :
    build m base D nm i =
      .fork (nm i) (build m base D nm (2*i)) (build m base D nm (2*i+1)) := by
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  rw [build,dite_eq_left ⟨lo,lt,d⟩]

theorem merge_build {a b : Cursor α} (w : Wired n t)
    (ha : Located t (build m base D nm) a) (hb : Located t (build m base D nm) b)
    (eq : path a.pos ∪ path b.pos = E) (old : E ⊆ parents n)
    (new : E ⊆ parents m) (dirty : E ⊆ D)
    (fringe : ∀ i ∈ E, ∀ j, (j = 2*i ∨ j = 2*i+1) → a.pos ≠ j → b.pos ≠ j →
      j ∉ E → j ∉ D ∧ base j = t j) :
    Correct (merge nm a b) (build m base D nm) nm E := by
  have ep : pending a b = E := eq
  rw [← ep]
  apply merge_spec
  refine ⟨w,ha,hb,ep ▸ old,?_,?_⟩
  · intro i hi
    rw [ep] at hi
    exact fork_eq i (new hi) (dirty hi)
  intro i hi j child xa xb rest
  rw [ep] at hi rest
  obtain ⟨stay,equal⟩ := fringe i hi j child xa xb rest
  rw [build_old nm stay,equal]

theorem locate {x : Node α} {u : Layout α} (w : Wired n t) (pos : 0 < i) (lt : i < 2*n)
    (eq : x = u i) : Located t u ((seek (t 1) i).replace x) := by
  rw [seek_spec w pos lt]
  exact ⟨pos,eq,rfl⟩

theorem seek_pos (w : Wired n t) (pos : 0 < i) (lt : i < 2*n) (x : Node α) :
    ((seek (t 1) i).replace x).pos = i := by
  rw [seek_spec w pos lt]
  rfl

theorem change_correct (w : Wired n t) (hv : v ∈ leaves n) (e : α) (nm : ℕ → α) :
    Correct (change (t 1) v e nm).out (rotate t n v e nm) nm (path v) := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  have here : Node.leaf e = rotate t n v e nm v := by rw [rotate_leaf nm e hv,ite_eq_left rfl]
  have loc := locate w (by omega) hi here
  have eq := seek_pos w (by omega) hi (.leaf e)
  refine merge_build w loc loc ?_ (path_parents hi) (path_parents hi) (Finset.Subset.refl _) ?_
  · rw [eq,Finset.union_self]
  intro i _ j _ ne _ miss
  rw [eq] at ne
  exact ⟨miss,Function.update_of_ne ne.symm _ _⟩

theorem change_bound (w : Wired n t) (hv : v ∈ leaves n) (e : α) (nm : ℕ → α) :
    (change (t 1) v e nm).Bounded n := by
  obtain ⟨lo,hi⟩ := leaf_iff.mp hv
  have cost := seek_cost w (by omega) hi
  exact ⟨Nat.le_succ _,cost.trans (by omega),le_rfl⟩

theorem grow_domain (hn : 0 < n) : addPath n = insert n (path n) := by
  rw [addPath,parent_step (by omega),show (2*n+1)/2 = n by omega]

theorem grow_value (hn : 0 < n) (t : Layout α) (e : α) (nm : ℕ → α) :
    grow t n e nm n = .fork (nm n) (t n) (.leaf e) := by
  have top : n ∈ parents (n+1) := Finset.mem_Ico.mpr ⟨hn,by omega⟩
  have dirty := (add_one hn).1
  have h : grow t n e nm n =
      .fork (nm n) (grow t n e nm (2*n)) (grow t n e nm (2*n+1)) := fork_eq n top dirty
  have left : 2*n ∈ leaves (n+1) := leaf_iff.mpr ⟨by omega,by omega⟩
  have right : 2*n+1 ∈ leaves (n+1) := leaf_iff.mpr ⟨by omega,by omega⟩
  rw [h,grow_leaf nm e left,grow_leaf nm e right,ite_eq_right (by omega),ite_eq_left rfl,
    ite_eq_left rfl]

theorem extend_correct (w : Wired n t) (e : α) (nm : ℕ → α) :
    Correct (extend (t 1) n e nm).out (grow t n e nm) nm (addPath n) := by
  by_cases h : n = 0
  · subst n
    have he : grow t 0 e nm 1 = .leaf e := by
      rw [grow_leaf nm e (by decide : 1 ∈ leaves (0+1)),ite_eq_left rfl]
    have hd : addPath 0 = ∅ := by rw [addPath,path,dite_eq_right (by decide)]
    have ok := empty (grow t 0 e nm) nm
    rw [he] at ok
    rw [hd]
    exact ok
  have pos := Nat.pos_of_ne_zero h
  have hi : n < 2*n := by omega
  have get : (seek (t 1) n).here = t n := by rw [seek_spec w pos hi]
  have val := grow_value pos t e nm
  have loc := locate w pos hi val.symm
  have eq := seek_pos w pos hi (.fork (nm n) (t n) (.leaf e))
  rw [extend,ite_eq_right h]
  dsimp only
  rw [get,show addPath n = insert n (path n) from grow_domain pos]
  have rest : Correct (merge nm
      ((seek (t 1) n).replace (.fork (nm n) (t n) (.leaf e)))
      ((seek (t 1) n).replace (.fork (nm n) (t n) (.leaf e)))) (grow t n e nm) nm (path n) := by
    refine merge_build w loc loc ?_ (path_parents hi) (path_parents (by omega)) ?_ ?_
    · rw [eq,Finset.union_self]
    · rw [grow_domain pos]
      exact Finset.subset_insert ..
    intro i mem j child ne _ clean
    rw [eq] at ne
    have lt := (path_lt mem).2
    refine ⟨by rw [grow_domain pos,Finset.mem_insert]; exact not_or.mpr ⟨ne.symm,clean⟩,?_⟩
    simp [growBase,show j ≠ 2*n by omega,show j ≠ 2*n+1 by omega]
  have out := rest.push (i := n) (fun _ hi ↦ (path_lt hi).2) (by
    unfold grow
    exact fork_eq n (Finset.mem_Ico.mpr ⟨pos,by omega⟩) (add_one pos).1)
  rw [val] at out
  exact out

theorem extend_bound (w : Wired n t) (e : α) (nm : ℕ → α) :
    (extend (t 1) n e nm).Bounded n := by
  unfold extend
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _,le_rfl⟩
  have cost := seek_cost w (v := n) (by omega) (by omega)
  exact ⟨Nat.le_succ _,cost.trans (by omega),le_rfl⟩

end BeeKEMVariants.Dynamic.D1Path
