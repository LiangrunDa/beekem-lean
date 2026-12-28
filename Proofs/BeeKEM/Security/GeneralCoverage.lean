module

public import Proofs.BeeKEM.Security.Rounds

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {w vs : List (Version P)}

def Covered (vs : List (Version P)) : Tree U P → Prop
  | .node l r w => Covered vs l ∧ Covered vs r ∧
      ∀ v, w = [v] → v ∈ vs ∧ (∃ p, p ∈ l.resolve ++ r.resolve) ∧
        ∀ p ∈ l.resolve ++ r.resolve, p ∈ v.recipients
  | _ => True

namespace Covered

theorem blank (hl : Covered vs l) (hr : Covered vs r) :
    Covered vs (.node l r []) := ⟨hl, hr, by simp⟩

theorem vacant (n : Nat) : Covered vs (Tree.vacant (U := U) n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : Covered vs t) : Covered vs t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Covered vs t) (u : U) (p : P.PK) : Covered vs (t.fill u p) := by
  induction t with
  | empty => trivial
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
    · exact h
  | _ => exact h

theorem finish (h : Covered vs t) : Covered vs (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf .. => exact blank h (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

variable [DecidableEq U] {x : U}

theorem remove (h : Covered vs t) (u : U) : Covered vs (t.removeMember u) := by
  induction t with
  | leaf => rw [Tree.removeMember]; split <;> trivial
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (ia h.1) (ib h.2.1)
  | _ => exact h

theorem live (h : t.key x ≠ none) : ∃ p, p ∈ t.resolve := by
  induction t with
  | leaf _ p => exact ⟨p, List.mem_singleton_self _⟩
  | node a b w ia ib =>
    have sub : ∃ p, p ∈ a.resolve ++ b.resolve := by
      by_cases ha : a.key x = none
      · obtain ⟨p, hp⟩ := ib (by simpa [Tree.key, ha] using h)
        exact ⟨p, List.mem_append_right _ hp⟩
      · obtain ⟨p, hp⟩ := ia ha
        exact ⟨p, List.mem_append_left _ hp⟩
    match w with
    | [v] => exact ⟨v.pk, List.mem_singleton_self _⟩
    | [] | _ :: _ :: _ => exact sub
  | _ => exact (h rfl).elim

theorem mergeNode {ds : List P.PK} {new : Option (Version P)}
    (hl : Covered vs l) (hr : Covered vs r) (has : l.key x ≠ none ∨ r.key x ≠ none)
    (src : ∀ v, new = some v → v ∈ vs) : Covered vs (Tree.mergeNode l r w ds new) := by
  unfold Tree.mergeNode
  split
  · exact blank hl hr
  · rename_i v
    split
    · split
      · rename_i cov
        refine ⟨hl, hr, ?_⟩
        intro b hb
        cases hb
        refine ⟨src v rfl, ?_, fun p hp ↦ ?_⟩
        · rcases has with ha | ha
          · obtain ⟨p, hp⟩ := live ha
            exact ⟨p, List.mem_append_left _ hp⟩
          · obtain ⟨p, hp⟩ := live ha
            exact ⟨p, List.mem_append_right _ hp⟩
        · simpa using List.all_eq_true.mp cov p hp
      · exact blank hl hr
    · exact ⟨hl, hr, by simp⟩

theorem splice {m : Patch P} (h : Covered vs t) (u : U) (ds : List P.PK)
    (src : ∀ v ∈ m.layers, v ∈ vs) : Covered vs (t.splice u m ds) := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node a b w ia ib =>
    have layer (v) (hv : m.layers.reverse[a.depth]? = some v) :=
      src v (List.mem_reverse.mp (List.mem_of_getElem? hv))
    simp only [Tree.splice]
    split_ifs
    · exact h
    · exact mergeNode (x := u) h.1 (ib h.2.1) (.inr (by simpa)) layer
    · exact mergeNode (x := u) (ia h.1) h.2.1 (.inl (by simpa)) layer
  | _ => exact h

end Covered

variable [DecidableEq U] {x : U} {p : P.PK} {N : Network U P} {s all : View} {i : Nat}

structure Indexed (N : Network U P) (all : View) (t : Tree U P) : Prop where
  unique : t.Unique
  owner : ∀ x p, t.key x = some p → HasPersonal N all x p
  covered : Covered (broadcasts N all) t

namespace Indexed

theorem left (h : Indexed N all (.node l r w)) : Indexed N all l :=
  ⟨h.unique.1, fun u q hu ↦ h.owner u q (by simp [Tree.key, hu]), h.covered.1⟩

theorem right (h : Indexed N all (.node l r w)) : Indexed N all r := by
  refine ⟨h.unique.2.1, ?_, h.covered.2.1⟩
  intro u q hu
  have ha := (h.unique.2.2 u).resolve_right (by simp [hu])
  exact h.owner u q (by simp [Tree.key, ha, hu])

theorem blank (h : Indexed N all (.node l r w)) : Indexed N all (.node l r []) :=
  ⟨h.unique, h.owner, Covered.blank h.covered.1 h.covered.2.1⟩

theorem personal (hi : i ∈ all) (he : (N.msg i).fresh = some (x, p)) :
    HasPersonal N all x p := by
  have eq : N.personal x (i+1) = some p := by simp [Network.personal, he]
  exact ⟨i+1, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ hi), by simp [eq]⟩, eq⟩

theorem one (h : Indexed N all t) (hi : i ∈ all) :
    Indexed N all (Batch.applyOne t (N.msg i)) := by
  refine ⟨?_, fun u q hu ↦ (Batch.one_key hu).elim (h.owner u q) (personal hi), ?_⟩
  · cases N.msg i with
    | add =>
      rw [Batch.applyOne]
      split
      · exact Tree.unique_add h.unique ‹_› _
      · exact h.unique
    | remove => exact Tree.unique_remove h.unique _
    | update => exact unique_splice h.unique _ _ _
  · cases he : N.msg i with
    | add =>
      rw [Batch.applyOne]
      split
      · exact (h.covered.grow.fill _ _).grow
      · exact h.covered
    | remove => exact h.covered.remove _
    | update u m ds =>
      exact h.covered.splice (m := m) u ds fun v hv ↦
        mem_broadcasts.mpr ⟨i, hi, by rw [he]; exact hv⟩

theorem pass (h : Indexed N all t) {ms : List (Message U P)}
    (src : ∀ a ∈ ms, ∃ i ∈ all, N.msg i = a) : Indexed N all (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact h
  | cons a ms ih =>
    obtain ⟨i, hi, rfl⟩ := src a (List.mem_cons_self ..)
    exact ih (h.one hi) fun b hb ↦ src b (List.mem_cons_of_mem _ hb)

theorem reinsert (h : Indexed N all t) (x : U) : Indexed N all (Batch.reinsert t x) := by
  have owner : ∀ y p, (Batch.reinsert t x).key y = some p → HasPersonal N all y p := by
    simpa only [Batch.key_reinsert] using h.owner
  refine ⟨?_, owner, ?_⟩ <;> unfold Batch.reinsert <;> split
  · exact h.unique
  · exact unique_splice h.unique _ _ _
  · exact h.covered
  · exact h.covered.splice _ _ (by simp)

theorem reorder (h : Indexed N all t) (xs : List U) : Indexed N all (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.reinsert x)

theorem reblank (h : Indexed N all t) (xs : List U) : Indexed N all (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    apply ih (t := t.removeMember x)
    refine ⟨Tree.unique_remove h.unique x, ?_, h.covered.remove x⟩
    intro u q hu
    rw [Tree.key_remove] at hu
    split at hu
    · contradiction
    · exact h.owner _ _ hu

theorem finish (h : Indexed N all t) : Indexed N all (Batch.finish t) :=
  ⟨unique_finish h.unique, by simpa only [Batch.key_finish] using h.owner, h.covered.finish⟩

theorem merge (h : Indexed N all t) {ms : List (Message U P)}
    (src : ∀ a ∈ ms, ∃ i ∈ all, N.msg i = a) : Indexed N all (Batch.merge t ms) :=
  (((h.pass src).reorder _).reblank _).finish

theorem start (N : Network U P) (all : View) :
    Indexed N all (Tree.createGroup N.creator N.initial) := by
  refine ⟨by simpa only [Network.start] using (checked_start N all).unique, ?_, Covered.blank (by trivial) (by trivial)⟩
  intro u q hq
  simp [Tree.createGroup, Tree.key] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨0, by simp [Network.issued, Network.personal], by simp [Network.personal]⟩

end Indexed

theorem materialize_indexed {K : Keys P} {ops : Nat → Action U P}
    (honest : N.Honest K ops all) (sub : s ⊆ all) : Indexed N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have ht := ih _ lt (lt.1.trans sub)
      rw [Network.materialize, dite_eq_left hs]
      dsimp only
      split
      · rename_i eq
        have hi := sub (s.max'_mem hs)
        obtain ⟨active, send⟩ := honest _ hi
        have hp : N.dag.prior s = N.dag.past (s.max' hs) :=
          (congrArg N.dag.prior eq).trans (N.dag.prior_event _)
        rw [← hp] at active send
        have step := ht.one hi
        rw [send, Action.applyOne_send (materialize_fits N _).perfect active] at step
        rw [send, Action.apply_send]
        exact step
      · apply ht.merge
        intro a ha
        obtain ⟨j, hj, eq⟩ := N.mem_payload.mp ha
        exact ⟨j, sub (N.dag.batch_sub s hj), eq⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact Indexed.start _ _

end Proofs.BeeKEM.Security
