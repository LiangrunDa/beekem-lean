module

public import Proofs.BeeKEM.Security.GeneralAdditions

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {w : List (Version P)}
  {N : Network U P} {s b : View} {M L : Finset U} {x : U} {d n : Nat}
  {ms : List (Message U P)}

theorem depth_le_grow (t : Tree U P) : t.depth ≤ t.grow.depth := by
  unfold Tree.grow
  split
  · exact le_rfl
  · exact Nat.le_succ _

theorem depth_le_add (t : Tree U P) (x : U) (p : P.PK) : t.depth ≤ (t.addMember x p).depth := by
  apply le_trans _ (depth_le_grow _)
  rw [Tree.depth_fill]
  exact depth_le_grow _

variable [DecidableEq U]

theorem depth_le_pass (t : Tree U P) (ms : List (Message U P)) :
    t.depth ≤ (Batch.pass t ms).depth := by
  induction ms generalizing t with
  | nil => exact le_rfl
  | cons m ms ih =>
    apply le_trans _ (ih (Batch.applyOne t m))
    cases m with
    | add => rw [Batch.applyOne]; split
             · exact depth_le_add _ _ _
             · exact le_rfl
    | remove | update => simp [Batch.applyOne]

theorem depth_le_merge (t : Tree U P) (ms : List (Message U P)) :
    t.depth ≤ (Batch.merge t ms).depth := by
  have blank (a : Tree U P) (xs : List U) : (Batch.reblank a xs).depth = a.depth := by
    induction xs generalizing a with
    | nil => rfl
    | cons u xs ih => exact (ih (a.removeMember u)).trans (Tree.depth_remove _ _)
  have order (a : Tree U P) (xs : List U) : (Batch.reorder a xs).depth = a.depth := by
    induction xs generalizing a with
    | nil => rfl
    | cons u xs ih =>
      refine (ih (Batch.reinsert a u)).trans ?_
      unfold Batch.reinsert
      split
      · rfl
      · exact Tree.depth_splice _ _ _ _
  have finish (a : Tree U P) : a.depth ≤ (Batch.finish a).depth := by
    match a with
    | .leaf .. => exact Nat.zero_le _
    | .node _ _ [] | .node _ _ [_] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact le_rfl
  unfold Batch.merge
  dsimp only
  apply le_trans _ (finish _)
  rw [blank, order]
  exact depth_le_pass _ _

theorem Barrier.depth_le (bar : Barrier N.dag b s) :
    (N.materialize b).depth ≤ (N.materialize s).depth := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = b
    · rw [eq]
    have hs : s.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ s ⊆ b from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    apply le_trans (ih _ lt (bar.restrict (bar.le_prior eq) lt.1))
    conv => rhs; rw [Network.materialize, dite_eq_left hs]
    dsimp only
    split
    · cases N.msg (s.max' hs) with
      | add => exact depth_le_add _ _ _
      | remove | update => simp [Message.apply]
    · exact depth_le_merge _ _

def FilledLeft (M : Finset U) (d : Nat) : Tree U P → Prop
  | .node l r _ => d ≤ l.depth →
      marked M l = true ∧ (∀ x ∉ M, r.key x = none) ∧ FilledLeft M d l
  | _ => True

namespace FilledLeft

theorem start (M : Finset U) (t : Tree U P) : FilledLeft M t.depth t := by
  cases t <;> simp [FilledLeft, Tree.depth]

theorem mono (h : FilledLeft M d t) (sub : M ⊆ L) : FilledLeft L d t := by
  induction t with
  | node l r w il _ =>
    intro le
    obtain ⟨mark, right, left⟩ := h le
    obtain ⟨x, hx, key⟩ := marked.witness mark
    exact ⟨marked.of_key (sub hx) key, fun y hy ↦ right y (fun e ↦ hy (sub e)), il left⟩
  | _ => trivial

theorem remove (h : FilledLeft M d t) (out : x ∉ M) : FilledLeft M d (t.removeMember x) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | node l r w il _ =>
    rw [Tree.removeMember]
    split
    · exact h
    intro le
    rw [Tree.depth_remove] at le
    obtain ⟨mark, right, left⟩ := h le
    obtain ⟨y, hy, key⟩ := marked.witness mark
    have ne : y ≠ x := fun e ↦ out (e ▸ hy)
    exact ⟨marked.of_key hy (by simpa only [Tree.key_remove, ne, ↓reduceIte] using key),
      fun z hz ↦ by simp [Tree.key_remove, right z hz], il left⟩
  | _ => trivial

theorem splice (h : FilledLeft M d t) (u : U) (m : Patch P) (ds : List P.PK) :
    FilledLeft M d (t.splice u m ds) := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node a b w ia _ =>
    simp only [Tree.splice]
    split_ifs
    · exact h
    · obtain ⟨z, he⟩ := Tree.mergeNode_shape a (b.splice u m ds) w ds m.layers.reverse[a.depth]?
      rw [he]
      intro le
      obtain ⟨mark, right, left⟩ := h le
      exact ⟨mark, fun y hy ↦ (Tree.key_splice_none ..).mpr (right y hy), left⟩
    · obtain ⟨z, he⟩ := Tree.mergeNode_shape (a.splice u m ds) b w ds m.layers.reverse[a.depth]?
      rw [he]
      intro le
      rw [Tree.depth_splice] at le
      obtain ⟨mark, right, left⟩ := h le
      exact ⟨by simpa using mark, right, ia left⟩
  | _ => trivial

private theorem filled_marked (tag : x ∈ M) (hs : t.space = true) (p : P.PK) :
    marked M (t.fill x p) = true := by
  induction t with
  | empty => simp [Tree.fill, marked, tag]
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs with hb ha
    · simp [marked, ib hb]
    · simp [marked, ia ha]
    · simp [Tree.space, hb, ha] at hs
  | _ => contradiction

theorem fill (h : FilledLeft M d t) (tag : x ∈ M) (p : P.PK) : FilledLeft M d (t.fill x p) := by
  induction t with
  | node a b w ia _ =>
    rw [Tree.fill]
    split_ifs with hb ha
    · intro le
      obtain ⟨mark, right, left⟩ := h le
      refine ⟨mark, fun y hy ↦ ?_, left⟩
      have ne : y ≠ x := fun e ↦ hy (e.symm ▸ tag)
      rw [Tree.key_fill_other _ _ ne, right y hy]
    · intro le
      rw [Tree.depth_fill] at le
      obtain ⟨_, right, left⟩ := h le
      exact ⟨filled_marked tag ha p, right, ia left⟩
    · exact h
  | _ => trivial

theorem add (h : FilledLeft M d t) (tag : x ∈ M) (space : t.space = true)
    (p : P.PK) : FilledLeft M d (t.addMember x p) := by
  have same : t.grow = t := by simp [Tree.grow, space]
  rw [Tree.addMember, same, Tree.grow]
  split
  · exact h.fill tag p
  · exact fun _ ↦ ⟨filled_marked tag space p,
      fun _ _ ↦ Tree.key_vacant _ _, h.fill tag p⟩

theorem pass (h : FilledLeft M d t) (fit : Fits t n)
    (keep : ∀ m ∈ ms, ∀ x ∈ M, ¬ m.Removes x)
    (order : ms.Pairwise (fun a b ↦ ∀ x, a.Adds x → ¬ b.Removes x)) :
    FilledLeft (M ∪ addedUsers ms) d (Batch.pass t ms) := by
  induction ms generalizing t n M with
  | nil => simpa [addedUsers, Batch.pass] using h
  | cons a ms ih =>
    obtain ⟨front, tail⟩ := List.pairwise_cons.mp order
    have rest (m) (hm : m ∈ ms) := keep m (List.mem_cons_of_mem _ hm)
    have next := fit.one a
    cases a with
    | update u m ds =>
      have eq : addedUsers (.update u m ds :: ms) = addedUsers ms := rfl
      rw [eq]
      exact ih (h.splice _ _ _) next rest tail
    | remove u ds =>
      have eq : addedUsers (.remove u ds :: ms) = addedUsers ms := rfl
      rw [eq]
      have out : u ∉ M := fun hu ↦ keep _ (List.mem_cons_self ..) u hu rfl
      exact ih (h.remove out) next rest tail
    | add u p =>
      have eq : M ∪ addedUsers (.add u p :: ms) = insert u M ∪ addedUsers ms := by
        ext y
        simp [addedUsers, Message.added]
      rw [eq]
      apply ih _ next _ tail
      · have prev := h.mono (Finset.subset_insert u M)
        rw [Batch.applyOne]
        split
        · exact prev.add (Finset.mem_insert_self ..) fit.space p
        · exact prev
      · intro m hm y hy
        rcases Finset.mem_insert.mp hy with rfl | my
        · exact front m hm _ rfl
        · exact rest m hm y my

end FilledLeft
end Proofs.BeeKEM.Security
