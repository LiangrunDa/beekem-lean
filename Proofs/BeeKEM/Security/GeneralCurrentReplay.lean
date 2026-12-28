module

public import Proofs.BeeKEM.Security.GeneralCurrentVersions

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {s all : View}
  {i : Nat} {t : Tree U P} {K : Keys P} {ops : Nat → Action U P}

namespace CurrentVersions

theorem apply (h : CurrentVersions N s t) (unique : t.Unique)
    (prior : ∀ e ∈ s, e < i) : CurrentVersions N (insert i s) ((N.msg i).apply t) := by
  cases sent : N.msg i with
  | add x p => exact (h.unchanged (i := i) (by intro b; rw [sent]; exact id)).add x p
  | remove x ds => exact (h.unchanged (i := i) (by intro b; rw [sent]; exact id)).remove x
  | update => exact h.install unique (.issue sent prior)

theorem one (h : CurrentVersions N s t) (unique : t.Unique)
    (prior : ∀ e ∈ s, e < i) :
    CurrentVersions N (insert i s) (Batch.applyOne t (N.msg i)) ∧
      (Batch.applyOne t (N.msg i)).Unique := by
  cases sent : N.msg i with
  | add x p =>
    have keep := h.unchanged (i := i) (by intro b; rw [sent]; exact id)
    rw [Batch.applyOne]
    split
    · rename_i miss
      exact ⟨keep.add x p, Tree.unique_add unique miss p⟩
    · exact ⟨keep, unique⟩
  | remove x ds =>
    exact ⟨(h.unchanged (i := i) (by intro b; rw [sent]; exact id)).remove x,
      Tree.unique_remove unique x⟩
  | update x m ds =>
    exact ⟨h.splice unique (.issue sent prior) ds, unique_splice unique x m ds⟩

theorem pass (h : CurrentVersions N s t) (unique : t.Unique) (ids : List Nat)
    (order : ids.Pairwise (· < ·)) (before : ∀ e ∈ s, ∀ i ∈ ids, e < i) :
    CurrentVersions N (s ∪ ids.toFinset) (Batch.pass t (ids.map N.msg)) ∧
      (Batch.pass t (ids.map N.msg)).Unique := by
  induction ids generalizing s t with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty]
    exact ⟨h, unique⟩
  | cons i ids ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp order
    obtain ⟨next, uniq⟩ := h.one unique (i := i) fun e he ↦ before e he i List.mem_cons_self
    have sets : s ∪ (i :: ids).toFinset = insert i s ∪ ids.toFinset := by
      ext
      simp
    rw [sets]
    apply ih next uniq later
    intro e he j hj
    exact (Finset.mem_insert.mp he).elim (fun eq ↦ eq.symm ▸ first j hj)
      (fun old ↦ before e old j (List.mem_cons_of_mem _ hj))

theorem reorder (h : CurrentVersions N s t) (unique : t.Unique) (xs : List U) :
    CurrentVersions N s (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons u xs ih =>
    apply ih (t := Batch.reinsert t u)
    · unfold Batch.reinsert
      split
      · exact h
      · exact h.splice unique (Write.empty ..) []
    · unfold Batch.reinsert
      split
      · exact unique
      · exact unique_splice unique u _ _

theorem reblank (h : CurrentVersions N s t) (xs : List U) :
    CurrentVersions N s (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons u xs ih => exact ih (h.remove u)

theorem finish (h : CurrentVersions N s t) : CurrentVersions N s (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf .. => exact blank h (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem merge (h : CurrentVersions N (N.dag.prior s) t) (unique : t.Unique) :
    CurrentVersions N s (Batch.merge t (N.payload s)) := by
  have prev : ∀ e ∈ N.dag.prior s, ∀ j ∈ (N.dag.batch s).sort, e < j :=
    fun _ he _ hj ↦ N.dag.ranked (N.dag.before_batch he ((Finset.mem_sort _).mp hj))
  obtain ⟨rows, uniq⟩ := h.pass unique _ (N.dag.batch s).sortedLT_sort.pairwise prev
  rw [Finset.sort_toFinset, N.dag.partition] at rows
  exact ((rows.reorder uniq _).reblank _).finish

end CurrentVersions

theorem materialize_current (honest : N.Honest K ops all) (sub : s ⊆ all) :
    CurrentVersions N s (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prior := ih _ lt (lt.1.trans sub)
      have unique := (materialize_indexed honest (lt.1.trans sub)).unique
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, _, rfl⟩ := event
        rw [N.dag.prior_event] at prior unique
        rw [Network.at_event]
        exact prior.apply unique fun _ h ↦ N.dag.ranked h
      · have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
        rw [Network.at_fork fork]
        exact prior.merge unique
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact CurrentVersions.blank (by trivial) (by trivial)

end Proofs.BeeKEM.Security
