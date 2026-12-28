module

public import Proofs.BeeKEMVariants.D1.Paths.Path

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap

variable {α : Type} {n i j k v : ℕ} {t u : Layout α} {nm : ℕ → α} {a b : Cursor α}

structure Located (t u : Layout α) (a : Cursor α) : Prop where
  pos : 0 < a.pos
  now : a.here = u a.pos
  above : a.stack = ancestors t a.pos

theorem Located.saved (ok : Located t u a) (eq : a.pos / 2 = i) (pos : 0 < i) :
    a.stack.headD a.here = t i := by
  rw [ok.above,ancestors,dite_eq_left (by omega),eq]
  rfl

theorem Located.ascend (ok : Located t u a) (pos : 0 < i) :
    Located t u (a.ascend i (u i)) := by
  unfold Cursor.ascend
  split
  · rename_i h
    refine ⟨pos,rfl,?_⟩
    rw [ok.above,ancestors,dite_eq_left (by omega),h]
    rfl
  exact ok

def pending (a b : Cursor α) := path a.pos ∪ path b.pos

theorem prior (h : j ∈ path v) : j ≤ v / 2 := by
  rw [path] at h
  split at h
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    exact (path_lt h).2.le
  simp at h

theorem path_hit (eq : v / 2 = i) (pos : 0 < i) : i ∈ path v := by
  rw [parent_step (by omega),eq]
  exact Finset.mem_insert_self ..

theorem pending_le (m : j ∈ pending a b) : j ≤ top a b := by
  rcases Finset.mem_union.mp m with h | h
  · exact (prior h).trans (le_max_left _ _)
  exact (prior h).trans (le_max_right _ _)

theorem top_mem (nz : top a b ≠ 0) : top a b ∈ pending a b := by
  have p := Nat.pos_of_ne_zero nz
  have alt : a.pos/2 = top a b ∨ b.pos/2 = top a b := by unfold top; omega
  rcases alt with e | e
  · exact Finset.mem_union_left _ (path_hit e p)
  exact Finset.mem_union_right _ (path_hit e p)

theorem remaining_lt (a : Cursor α) (x : Node α) (le : a.pos/2 ≤ i)
    (h : j ∈ path (a.ascend i x).pos) : j < i := by
  unfold Cursor.ascend at h
  split at h
  · exact (path_lt h).2
  exact lt_of_le_of_lt (prior h) (lt_of_le_of_ne le (by assumption))

theorem remaining_eq (a : Cursor α) (x : Node α) (nz : i ≠ 0) (ne : j ≠ i) :
    j ∈ path a.pos ↔ j ∈ path (a.ascend i x).pos := by
  unfold Cursor.ascend
  split
  · rename_i e
    rw [parent_step (by omega : 2 ≤ a.pos),e,Finset.mem_insert]
    exact or_iff_right ne
  rfl

theorem pending_lt (x : Node α)
    (h : j ∈ pending (a.ascend (top a b) x) (b.ascend (top a b) x)) :
    j < top a b := by
  rcases Finset.mem_union.mp h with e | e
  · exact remaining_lt _ _ (le_max_left _ _) e
  exact remaining_lt _ _ (le_max_right _ _) e

theorem pending_eq (nz : top a b ≠ 0) (x : Node α) :
    pending a b = insert (top a b) (pending (a.ascend (top a b) x) (b.ascend (top a b) x)) := by
  ext j
  by_cases h : j = top a b
  · subst j
    exact iff_of_true (top_mem nz) (Finset.mem_insert_self ..)
  rw [Finset.mem_insert,or_iff_right h,pending,pending,Finset.mem_union,Finset.mem_union,
    remaining_eq a x nz h,remaining_eq b x nz h]

structure Ready (n : ℕ) (t u : Layout α) (nm : ℕ → α) (a b : Cursor α) : Prop where
  wired : Wired n t
  left : Located t u a
  right : Located t u b
  inside : pending a b ⊆ parents n
  changed : ∀ i ∈ pending a b, u i = .fork (nm i) (u (2*i)) (u (2*i+1))
  fringe : ∀ i ∈ pending a b, ∀ j, (j = 2*i ∨ j = 2*i+1) →
    a.pos ≠ j → b.pos ≠ j → j ∉ pending a b → u j = t j

namespace Ready

theorem saved_eq (h : Ready n t u nm a b) (nz : top a b ≠ 0) :
    saved a b (top a b) = t (top a b) := by
  unfold saved
  split
  · exact h.left.saved (by assumption) (Nat.pos_of_ne_zero nz)
  exact h.right.saved (by unfold top at *; omega) (Nat.pos_of_ne_zero nz)

theorem child_eq (h : Ready n t u nm a b) (nz : top a b ≠ 0)
    (e : j = 2*top a b ∨ j = 2*top a b+1) :
    resolve a b (saved a b (top a b)) j = u j := by
  rw [h.saved_eq nz,resolve]
  split
  · rename_i eq
    exact h.left.now.trans (congrArg u eq)
  split
  · rename_i eq
    exact h.right.now.trans (congrArg u eq)
  rw [branch_eq h.wired (h.inside (top_mem nz)) e]
  exact (h.fringe _ (top_mem nz) _ e (by assumption) (by assumption)
    (fun m ↦ (show top a b < j by omega).not_ge (pending_le m))).symm

theorem parent_eq (h : Ready n t u nm a b) (nz : top a b ≠ 0) :
    parent nm a b (top a b) = u (top a b) := by
  dsimp only [parent]
  rw [h.child_eq nz (.inl rfl),h.child_eq nz (.inr rfl)]
  exact (h.changed _ (top_mem nz)).symm

theorem next (h : Ready n t u nm a b) (nz : top a b ≠ 0) :
    Ready n t u nm (a.ascend (top a b) (u (top a b))) (b.ascend (top a b) (u (top a b))) := by
  let i := top a b
  let y := u i
  let rest := pending (a.ascend i y) (b.ascend i y)
  have sub : rest ⊆ pending a b := by rw [pending_eq nz y]; exact Finset.subset_insert ..
  have pos : 0 < i := Nat.pos_of_ne_zero nz
  refine ⟨h.wired,h.left.ascend pos,h.right.ascend pos,sub.trans h.inside,
    fun _ m ↦ h.changed _ (sub m),?_⟩
  intro p hp j child ne₁ ne₂ fresh
  have lt : p < i := pending_lt y hp
  have div : j/2 = p := by omega
  have avoid (a : Cursor α) (neq : (a.ascend i y).pos ≠ j) : a.pos ≠ j := by
    intro eq
    exact neq (by rw [Cursor.ascend,ite_eq_right (by omega),eq])
  have ne : j ≠ i := by
    intro eq
    have alt : a.pos/2 = i ∨ b.pos/2 = i := by unfold i top; omega
    rcases alt with e | e
    · exact ne₁ (by change (a.ascend i y).pos = j; rw [Cursor.ascend,ite_eq_left e]; exact eq.symm)
    exact ne₂ (by change (b.ascend i y).pos = j; rw [Cursor.ascend,ite_eq_left e]; exact eq.symm)
  apply h.fringe p (sub hp) j child (avoid a ne₁) (avoid b ne₂)
  rw [pending_eq nz y,Finset.mem_insert]
  exact fun m ↦ fresh (m.resolve_left ne)

theorem done (h : Ready n t u nm a b) (zero : top a b = 0) :
    Correct ⟨a.here,[],0⟩ u nm (pending a b) := by
  have none : pending a b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i m
    have lo : 0 < i := (Finset.mem_Ico.mp (h.inside m)).1
    exact lo.not_ge ((pending_le m).trans_eq zero)
  have pos := h.left.pos
  have eq : a.pos = 1 := by unfold top at zero; omega
  rw [none,h.left.now,eq]
  exact empty _ _

end Ready

theorem merge_spec {a b : Cursor α} (h : Ready n t u nm a b) :
    Correct (merge nm a b) u nm (pending a b) := by
  rw [merge]
  split
  · exact h.done (by assumption)
  rename_i nz
  dsimp only
  rw [h.parent_eq nz,pending_eq nz (u (top a b))]
  exact (merge_spec (h.next nz)).push (fun _ m ↦ pending_lt _ m) (h.changed _ (top_mem nz))
termination_by a.pos + b.pos
decreasing_by exact decreases a b _ (by assumption)

end BeeKEMVariants.Dynamic.D1Path
