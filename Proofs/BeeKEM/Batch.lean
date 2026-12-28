module

public import Proofs.BeeKEM.Versions

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite} {K : Keys P}

namespace Message

def Adds (x : U) : Message U P → Prop
  | .add y _ => x = y
  | _ => False

def Removes (x : U) : Message U P → Prop
  | .remove y _ => x = y
  | _ => False

def added : Message U P → Option U
  | .add x _ => some x
  | _ => none

def removed : Message U P → Option U
  | .remove x _ => some x
  | _ => none

end Message

namespace Batch

variable [DecidableEq U] {t : Tree U P} {m : Message U P} {ms : List (Message U P)}
  {x : U} {p : P.PK}

def applyOne (t : Tree U P) : Message U P → Tree U P
  | .add y q => if t.key y = none then t.addMember y q else t
  | .remove y _ => t.removeMember y
  | .update u path ds => t.splice u path ds

theorem one_wf (ht : t.WellFormed K) (hm : m.Sound K) : (applyOne t m).WellFormed K := by
  cases m with
  | add =>
    rw [applyOne]
    split
    · exact ht.add ‹_› _
    · exact ht
  | remove => exact ht.remove _
  | update => exact Tree.wellFormed_splice ht _ hm _

theorem one_member (t : Tree U P) (m : Message U P) (x : U) :
    (applyOne t m).Member x ↔ (t.Member x ∨ m.Adds x) ∧ ¬ m.Removes x := by
  cases m with
  | add y q =>
    rw [applyOne]
    split
    · rename_i h
      by_cases hx : x = y <;>
        simp [Tree.Member, Tree.key_add _ _ _ _ h, Message.Adds, Message.Removes, hx]
    · rename_i h
      have hy : t.Member y := by simpa [Tree.Member] using Option.ne_none_iff_exists'.mp h
      by_cases hx : x = y <;> simp [Message.Adds, Message.Removes, hx, hy]
  | remove y ds =>
    by_cases hx : x = y <;> simp [applyOne, Tree.Member, Tree.key_remove, hx,
      Message.Adds, Message.Removes]
  | update u path ds =>
    simp [applyOne, Tree.Member, Message.Adds, Message.Removes, ← Option.ne_none_iff_exists']

theorem one_key (h : (applyOne t m).key x = some p) :
    t.key x = some p ∨ m.fresh = some (x, p) := by
  cases m with
  | add y q =>
    rw [applyOne] at h
    split at h
    · rename_i h0
      rw [Tree.key_add _ _ _ _ h0] at h
      split at h <;> simp_all [Message.fresh]
    · exact .inl h
  | remove =>
    rw [applyOne, Tree.key_remove] at h
    split at h
    · contradiction
    · exact .inl h
  | update =>
    rw [applyOne, Tree.key_splice] at h
    split at h <;> simp_all [Message.fresh]

def pass (t : Tree U P) (ms : List (Message U P)) : Tree U P := ms.foldl applyOne t

theorem pass_wf (ht : t.WellFormed K) (hm : ∀ m ∈ ms, m.Sound K) :
    (pass t ms).WellFormed K := by
  induction ms generalizing t with
  | nil => exact ht
  | cons m ms ih =>
    exact ih (one_wf ht (hm m (by simp))) fun a ha ↦ hm a (by simp [ha])

theorem pass_member (no : ∀ m ∈ ms, ¬ m.Removes x) :
    (pass t ms).Member x ↔ t.Member x ∨ ∃ m ∈ ms, m.Adds x := by
  induction ms generalizing t with
  | nil => simp [pass]
  | cons m ms ih =>
    change (pass (applyOne t m) ms).Member x ↔ _
    rw [ih (fun a ha ↦ no a (by simp [ha])), one_member]
    simp [no m (by simp), or_assoc]

theorem pass_key (h : (pass t ms).key x = some p) :
    t.key x = some p ∨ ∃ m ∈ ms, m.fresh = some (x, p) := by
  induction ms generalizing t with
  | nil => exact .inl h
  | cons m ms ih =>
    rcases ih (t := applyOne t m) h with ha | ⟨b, hb, he⟩
    · exact (one_key ha).imp_right fun he ↦ ⟨m, by simp, he⟩
    · exact .inr ⟨b, by simp [hb], he⟩

def reinsert (t : Tree U P) (x : U) : Tree U P :=
  match t.key x with
  | none => t
  | some p => t.splice x ⟨p, []⟩ []

theorem reinsert_wf (ht : t.WellFormed K) (x : U) : (reinsert t x).WellFormed K := by
  unfold reinsert
  split
  · exact ht
  · exact Tree.wellFormed_splice ht x (by simp [Patch.Sound]) _

@[simp] theorem key_reinsert (t : Tree U P) (x y : U) : (reinsert t y).key x = t.key x := by
  unfold reinsert
  split
  · rfl
  · rename_i p h
    rw [Tree.key_splice]
    split <;> simp_all

def reorder (t : Tree U P) (xs : List U) := xs.foldl reinsert t

theorem reorder_wf (ht : t.WellFormed K) (xs : List U) : (reorder t xs).WellFormed K := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x _ ih => exact ih (reinsert_wf ht x)

@[simp] theorem key_reorder (t : Tree U P) (xs : List U) (x : U) :
    (reorder t xs).key x = t.key x := by
  induction xs generalizing t <;> simp_all [reorder]

def reblank (t : Tree U P) (xs : List U) := xs.foldl (fun a x ↦ a.removeMember x) t

theorem reblank_wf (ht : t.WellFormed K) (xs : List U) : (reblank t xs).WellFormed K := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x _ ih => exact ih (ht.remove x)

theorem key_reblank (t : Tree U P) (xs : List U) (x : U) :
    (reblank t xs).key x = if x ∈ xs then none else t.key x := by
  induction xs generalizing t with
  | nil => simp [reblank]
  | cons y ys ih =>
    change (reblank (t.removeMember y) ys).key x = _
    simp only [ih, Tree.key_remove, List.mem_cons]
    split_ifs <;> grind

def finish : Tree U P → Tree U P
  | .node l r [_] => .node l r []
  | .leaf u p => .createGroup u p
  | t => t

theorem finish_wf (ht : t.WellFormed K) : (finish t).WellFormed K := by
  match t with
  | .node _ _ [_] =>
    exact ⟨Tree.valid_blank ht.valid.1 ht.valid.2.1, ht.perfect, ht.unique⟩
  | .leaf u p => exact Tree.wellFormed_create u p
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact ht

@[simp] theorem key_finish (t : Tree U P) (x : U) : (finish t).key x = t.key x := by
  unfold finish
  split <;> simp [Tree.key, Tree.createGroup]

def merge (t : Tree U P) (ms : List (Message U P)) : Tree U P :=
  let out := ms.filterMap Message.removed
  let added := (ms.filterMap Message.added).eraseDups.filter (fun x ↦ x ∉ out)
  finish (reblank (reorder (pass t ms) added) out)

theorem merge_wf (ht : t.WellFormed K) (hm : ∀ m ∈ ms, m.Sound K) :
    (merge t ms).WellFormed K :=
  finish_wf (reblank_wf (reorder_wf (pass_wf ht hm) _) _)

theorem no_secret (K : Keys P) (t : Tree U P) (ms : List (Message U P)) :
    (merge t ms).secret K = none := by
  suffices ∀ a : Tree U P, (finish a).secret K = none from this _
  intro a
  match a with
  | .node _ _ [_] | .node _ _ [] | .node _ _ (_ :: _ :: _)
  | .leaf .. | .empty | .tomb _ => rfl

omit [DecidableEq U] in
theorem out_iff : x ∈ ms.filterMap Message.removed ↔ ∃ m ∈ ms, m.Removes x := by
  rw [List.mem_filterMap]
  apply exists_congr
  intro m
  cases m <;> simp [Message.removed, Message.Removes, eq_comm]

theorem key_merge (t : Tree U P) (ms : List (Message U P)) (x : U) :
    (merge t ms).key x = if x ∈ ms.filterMap Message.removed then none else (pass t ms).key x := by
  simp [merge, key_reblank]

theorem membership (t : Tree U P) (ms : List (Message U P)) (x : U) :
    (merge t ms).Member x ↔
      (t.Member x ∨ ∃ m ∈ ms, m.Adds x) ∧ ¬ ∃ m ∈ ms, m.Removes x := by
  simp only [Tree.Member, key_merge]
  by_cases hr : ∃ m ∈ ms, m.Removes x
  · simp only [ite_eq_left (out_iff.mpr hr)]
    simp [hr]
  · have hn : x ∉ ms.filterMap Message.removed := mt out_iff.mp hr
    simp only [ite_eq_right hn]
    have h := pass_member (t := t) (ms := ms) (x := x)
      (fun m hm he ↦ hr ⟨m, hm, he⟩)
    simpa [Tree.Member, hr] using h

theorem key_origin (h : (merge t ms).key x = some p) :
    t.key x = some p ∨ ∃ m ∈ ms, m.fresh = some (x, p) := by
  rw [key_merge] at h
  split at h
  · contradiction
  · exact pass_key h

end Batch
end Proofs.BeeKEM
