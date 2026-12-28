module

public import Proofs.BeeKEM.Security.GeneralLayerDependency
public import Proofs.BeeKEM.Security.Splice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {N : Network U P} {s b : View} {x u : U}
  {i : Nat} {v : Version P} {m : Patch P}
  {t l r : Tree U P} {w : List (Version P)}

def LastUpdate (N : Network U P) (s : View) (x : U) (i : Nat) : Prop :=
  i ∈ s ∧ (N.msg i).Rotates x ∧ ∀ j ∈ s, (N.msg j).Rotates x → j ≤ i

def CurrentVersion (N : Network U P) (s : View) (x : U) (v : Version P) : Prop :=
  ∃ i, LastUpdate N s x i ∧ v ∈ (N.msg i).versions

variable [DecidableEq U]

def CurrentVersions (N : Network U P) (s : View) : Tree U P → Prop
  | .node l r w => CurrentVersions N s l ∧ CurrentVersions N s r ∧
      ∀ v, w = [v] → ∃ x, (l.node r w).key x ≠ none ∧ CurrentVersion N s x v
  | _ => True

namespace CurrentVersions

theorem blank (hl : CurrentVersions N s l) (hr : CurrentVersions N s r) :
    CurrentVersions N s (.node l r []) :=
  ⟨hl, hr, fun _ he ↦ nomatch he⟩

theorem vacant (N : Network U P) (s : View) (d : Nat) :
    CurrentVersions N s (Tree.vacant d) := by
  induction d with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : CurrentVersions N s t) : CurrentVersions N s t.grow := by
  rw [Tree.grow]
  split
  · exact h
  · exact blank h (vacant ..)

theorem fill (h : CurrentVersions N s t) (a : U) (p : P.PK) :
    CurrentVersions N s (t.fill a p) := by
  induction t with
  | node l r w il ir =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ir h.2.1)
    · exact blank (il h.1) h.2.1
    · exact h
  | _ => trivial

theorem add (h : CurrentVersions N s t) (a : U) (p : P.PK) :
    CurrentVersions N s (t.addMember a p) := (h.grow.fill a p).grow

theorem remove (h : CurrentVersions N s t) (a : U) :
    CurrentVersions N s (t.removeMember a) := by
  induction t with
  | node l r w il ir =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (il h.1) (ir h.2.1)
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | _ => trivial

theorem unaffected (h : CurrentVersions N s t)
    (miss : ∀ x, (N.msg i).Rotates x → t.key x = none) :
    CurrentVersions N (insert i s) t := by
  induction t with
  | node l r w il ir =>
    refine ⟨il h.1 (fun x rot ↦ (Tree.none_children (miss x rot)).1),
      ir h.2.1 (fun x rot ↦ (Tree.none_children (miss x rot)).2), ?_⟩
    intro v eq
    obtain ⟨a, active, e, ⟨he, own, last⟩, used⟩ := h.2.2 v eq
    refine ⟨a, active, e, ⟨Finset.mem_insert_of_mem he, own, ?_⟩, used⟩
    intro j hj rot
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact (active (miss a rot)).elim
    · exact last j old rot
  | _ => trivial

theorem unchanged (h : CurrentVersions N s t) (skip : ∀ a, ¬ (N.msg i).Rotates a) :
    CurrentVersions N (insert i s) t :=
  h.unaffected (fun a rot ↦ (skip a rot).elim)

structure Write (N : Network U P) (s b : View) (u : U) (m : Patch P) : Prop where
  other : ∀ t : Tree U P, CurrentVersions N s t → t.key u = none → CurrentVersions N b t
  fresh : ∀ v ∈ m.layers, CurrentVersion N b u v

theorem Write.issue {ds : List P.PK} (sent : N.msg i = .update u m ds)
    (earlier : ∀ j ∈ s, j < i) : Write N s (insert i s) u m := by
  constructor
  · intro t h miss
    apply h.unaffected
    intro a rot
    rw [sent, Message.Rotates] at rot
    exact rot.symm ▸ miss
  · intro v hv
    refine ⟨i, ⟨Finset.mem_insert_self .., by rw [sent]; rfl, ?_⟩, ?_⟩
    · intro j hj _
      exact (Finset.mem_insert.mp hj).elim Eq.le fun mem ↦ (earlier j mem).le
    · rwa [sent, Message.versions]

theorem Write.down (row : Write N s b u m) : Write N s b u m.down :=
  ⟨row.other, fun v hv ↦ row.fresh v (List.mem_of_mem_tail hv)⟩

theorem Write.empty (N : Network U P) (s : View) (u : U) (p : P.PK) :
    Write N s s u ⟨p, []⟩ :=
  ⟨fun _ h _ ↦ h, fun _ mem ↦ False.elim (List.not_mem_nil mem)⟩

theorem install (h : CurrentVersions N s t) (uniq : t.Unique) (row : Write N s b u m) :
    CurrentVersions N b (t.install u m) := by
  induction t generalizing m with
  | node l r w il ir =>
    rw [Tree.install]
    split_ifs with left right
    · exact row.other _ h (by simp [Tree.key, left, right])
    · refine ⟨row.other _ h.1 left, ir h.2.1 uniq.2.1 row.down, ?_⟩
      intro v eq
      have mem : v ∈ m.layers.take 1 := eq.symm ▸ List.mem_singleton_self v
      exact ⟨u, by simp [Tree.key, left, Tree.key_install, right],
        row.fresh v (List.mem_of_mem_take mem)⟩
    · have absent := (uniq.2.2 u).resolve_left left
      refine ⟨il h.1 uniq.1 row.down, row.other _ h.2.1 absent, ?_⟩
      intro v eq
      have mem : v ∈ m.layers.take 1 := eq.symm ▸ List.mem_singleton_self v
      exact ⟨u, by simp [Tree.key, Tree.key_install, left],
        row.fresh v (List.mem_of_mem_take mem)⟩
  | leaf => rw [Tree.install]; split <;> trivial
  | _ => trivial

theorem mergeNode (hl : CurrentVersions N b l) (hr : CurrentVersions N b r)
    (row : Write N s b u m) (live : (l.node r []).key u ≠ none)
    (w : List (Version P)) (ds : List P.PK) (d : Nat) :
    CurrentVersions N b (Tree.mergeNode l r w ds m.layers.reverse[d]?) := by
  unfold Tree.mergeNode
  split
  · exact blank hl hr
  · rename_i v hv
    split
    · split
      · refine ⟨hl, hr, ?_⟩
        intro a eq
        obtain rfl := List.singleton_inj.mp eq
        exact ⟨u, live, row.fresh v (List.mem_reverse.mp (List.mem_of_getElem? hv))⟩
      · exact blank hl hr
    · exact ⟨hl, hr, fun _ eq ↦ by simp at eq⟩

theorem splice (h : CurrentVersions N s t) (uniq : t.Unique) (row : Write N s b u m)
    (ds : List P.PK) : CurrentVersions N b (t.splice u m ds) := by
  induction t with
  | node l r w il ir =>
    rw [Tree.splice]
    split_ifs with left right
    · exact row.other _ h (by simp [Tree.key, left, right])
    · exact mergeNode (row.other _ h.1 left) (ir h.2.1 uniq.2.1) row
        (by simp [Tree.key, left, right]) _ _ _
    · have absent := (uniq.2.2 u).resolve_left left
      exact mergeNode (il h.1 uniq.1) (row.other _ h.2.1 absent) row
        (by simp [Tree.key, left, absent]) _ _ _
  | leaf => rw [Tree.splice]; split <;> trivial
  | _ => trivial

end CurrentVersions
end Proofs.BeeKEM.Security
