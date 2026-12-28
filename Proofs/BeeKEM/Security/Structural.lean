module

public import Proofs.BeeKEM.Security.Symbolic
public import Proofs.BeeKEM.Security.Splice

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {P : Suite} {U : Type} [DecidableEq U] {t : Tree U P}
  {N : Network U P} {all s : View} {x : U} {p : P.PK}

namespace Certified

variable {reg : P.PK → Prop} {vs : List (Version P)}

theorem key_registered (h : Certified reg vs t) (hk : t.key x = some p) : reg p := by
  induction t with
  | leaf =>
    rw [Tree.key] at hk
    split at hk
    · cases hk
      exact h
    · contradiction
  | node l r w il ir =>
    rw [Tree.key] at hk
    cases hl : l.key x with
    | none =>
      rw [hl] at hk
      exact ir h.2.1 hk
    | some q =>
      rw [hl] at hk
      cases hk
      exact il h.1 hl
  | _ => contradiction

theorem splice_empty (h : Certified reg vs t) (hp : reg p) (u : U) (ds : List P.PK) :
    Certified reg vs (t.splice u ⟨p, []⟩ ds) := by
  induction t with
  | leaf =>
    rw [Tree.splice]
    split
    · exact hp
    · exact h
  | node l r w il ir =>
    simp only [Tree.splice, List.reverse_nil, List.getElem?_nil]
    split_ifs
    · exact h
    · exact blank h.1 (ir h.2.1)
    · exact blank (il h.1) h.2.1
  | _ => exact h

end Certified

namespace Checked

theorem add (h : Checked N all t) (space : t.space = true) (absent : t.key x = none)
    (hp : Registered N all p) : Checked N all (t.addMember x p) :=
  ⟨Tree.unique_add h.unique absent p, (h.origins.grow.fill x hp).grow, h.roots.add space x p⟩

theorem remove (h : Checked N all t) (x : U) : Checked N all (t.removeMember x) :=
  ⟨Tree.unique_remove h.unique x, h.origins.remove x, h.roots.remove x⟩

theorem reinsert (h : Checked N all t) (x : U) : Checked N all (Batch.reinsert t x) := by
  unfold Batch.reinsert
  split
  · exact h
  · rename_i p hk
    exact ⟨unique_splice h.unique _ _ _, h.origins.splice_empty (h.origins.key_registered hk) _ _,
      h.roots.splice_empty _ _ _⟩

theorem reorder (h : Checked N all t) (xs : List U) : Checked N all (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.reinsert x)

theorem reblank (h : Checked N all t) (xs : List U) : Checked N all (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.remove x)

theorem finish (h : Checked N all t) : Checked N all (Batch.finish t) :=
  ⟨unique_finish h.unique, h.origins.finish, h.roots.finish⟩

theorem of_pass {ms : List (Message U P)} (h : Checked N all (Batch.pass t ms)) :
    Checked N all (Batch.merge t ms) :=
  ((h.reorder _).reblank _).finish

end Checked

theorem space_remove (t : Tree U P) (x : U) : (t.removeMember x).space = t.space := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> rfl
  | node l r w il ir => rw [Tree.removeMember]; split <;> simp [Tree.space, il, ir]
  | _ => rfl

theorem Checked.pass_structural {ms : List (Message U P)} (h : Checked N all t)
    (space : t.space = true)
    (recorded : ∀ m ∈ ms, ∃ i ∈ all, N.msg i = m)
    (structural : ∀ m ∈ ms, ∀ u path ds, m ≠ .update u path ds) :
    Checked N all (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact h
  | cons m ms ih =>
    have step : Checked N all (Batch.applyOne t m) ∧ (Batch.applyOne t m).space = true := by
      cases m with
      | add u q =>
        obtain ⟨i, hi, hm⟩ := recorded _ List.mem_cons_self
        rw [Batch.applyOne]
        split
        · have reg : Registered N all q :=
            registered_fresh hi (x := u) (by rw [hm, Message.fresh])
          exact ⟨h.add space ‹_› reg, Tree.grow_space _⟩
        · exact ⟨h, space⟩
      | remove u ds => exact ⟨h.remove u, (space_remove t u).trans space⟩
      | update u path ds => exact (structural _ List.mem_cons_self u path ds rfl).elim
    exact ih step.1 step.2 (fun a ha ↦ recorded a (List.mem_cons_of_mem _ ha))
      (fun a ha ↦ structural a (List.mem_cons_of_mem _ ha))

theorem checked_structural (sub : s ⊆ all) (hf : N.dag.Fork s)
    (prev : Checked N all (N.materialize (N.dag.prior s)))
    (structural : ∀ i ∈ N.dag.batch s, ∀ u m ds, N.msg i ≠ .update u m ds) :
    Checked N all (N.materialize s) := by
  rw [Network.at_fork hf]
  apply Checked.of_pass
  apply prev.pass_structural (materialize_space _ _)
  · intro m hm
    obtain ⟨i, hi, eq⟩ := N.mem_payload.mp hm
    exact ⟨i, sub (N.dag.batch_sub s hi), eq⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := N.mem_payload.mp hm
    exact structural i hi

end Proofs.BeeKEM.Security
