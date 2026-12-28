module

public import Proofs.BeeKEM.Security.GeneralRosterAuthors

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {N : Network U P} {s : View} {c i : Nat} {z : Tags U} {t : Tree U P}

structure Tagged (N : Network U P) (s : View) (z : Tags U) (t : Tree U P) : Prop where
  tied : Tied N s z t
  current : CurrentVersions N (authors N s z) t

theorem Tagged.one (h : Tagged y.net s z t) (log : Aligned y g qs)
    (unique : t.Unique) (hi : i ∈ y.seen) (earlier : ∀ e ∈ s, e < i) :
    Tagged y.net (insert i s) (push qs z i) (Batch.applyOne t (y.net.msg i)) ∧
      (Batch.applyOne t (y.net.msg i)).Unique := by
  have post := h.tied.one log hi
  obtain ⟨cur, uniq⟩ := h.current.one unique (i := i) (fun e he ↦ earlier e (authors_subset he))
  exact ⟨⟨post, log.keep hi earlier post cur⟩, uniq⟩

theorem Tagged.apply
    (h : Tagged y.net (y.net.dag.past i) z (y.net.materialize (y.net.dag.past i)))
    (log : Aligned y g qs) (hi : i ∈ y.seen) :
    Tagged y.net (y.net.dag.atEvent i) (push qs z i)
      ((y.net.msg i).apply (y.net.materialize (y.net.dag.past i))) := by
  have post := h.tied.apply log hi
  have unique := (materialize_indexed y.honest (y.closed _ hi)).unique
  refine ⟨post, log.keep hi (fun _ he ↦ y.net.dag.ranked he) post ?_⟩
  exact h.current.apply unique (fun _ he ↦ y.net.dag.ranked (authors_subset he))

theorem Tagged.pass (h : Tagged y.net s z t) (log : Aligned y g qs)
    (unique : t.Unique) (ids : List Nat) (part : ∀ i ∈ ids, i ∈ y.seen)
    (order : ids.Pairwise (· < ·)) (before : ∀ e ∈ s, ∀ i ∈ ids, e < i) :
    Tagged y.net (s ∪ ids.toFinset) (Roster.pass qs z ids) (Batch.pass t (ids.map y.net.msg)) ∧
      (Batch.pass t (ids.map y.net.msg)).Unique := by
  induction ids generalizing s z t with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty]
    exact ⟨h, unique⟩
  | cons i ids ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp order
    obtain ⟨next, uniq⟩ := h.one log unique (part i List.mem_cons_self)
      (fun e he ↦ before e he i List.mem_cons_self)
    have sets : s ∪ (i :: ids).toFinset = insert i s ∪ ids.toFinset := by ext; simp
    rw [sets]
    apply ih next uniq (fun _ hj ↦ part _ (List.mem_cons_of_mem _ hj)) later
    intro e he j hj
    exact (Finset.mem_insert.mp he).elim (fun eq ↦ eq.symm ▸ first j hj)
      (fun old ↦ before e old j (List.mem_cons_of_mem _ hj))

theorem Tagged.merge (h : Tagged y.net (y.net.dag.prior s) z t)
    (log : Aligned y g qs) (unique : t.Unique) (sub : s ⊆ y.seen) :
    Tagged y.net s (batch qs z (y.net.dag.batch s).sort) (Batch.merge t (y.net.payload s)) := by
  have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
    fun _ hi ↦ sub (y.net.dag.batch_sub _ ((Finset.mem_sort _).mp hi))
  obtain ⟨rows, uniq⟩ := h.pass log unique _ part (y.net.dag.batch s).sortedLT_sort.pairwise
    (fun _ he _ hj ↦ y.net.dag.ranked (y.net.dag.before_batch he ((Finset.mem_sort _).mp hj)))
  rw [Finset.sort_toFinset, y.net.dag.partition] at rows
  have post := h.tied.merge log sub
  refine ⟨post, relabel (s := authors y.net s (Roster.pass qs z (y.net.dag.batch s).sort)) ?_ ?_⟩
  · exact ((rows.current.reorder uniq _).reblank _).finish
  intro x live i last
  have active := mt (post.none_iff x).mp live
  obtain ⟨mem, rot, label⟩ := last_iff.mp last
  apply last_iff.mpr
  refine ⟨mem, rot, ?_⟩
  simp only [batch] at active ⊢
  split
  · rename_i gone
    exact (active (ite_eq_left gone)).elim
  · exact label

theorem Aligned.replay_tagged (log : Aligned y g qs) (hc : c ∈ y.seen)
    (sub : s ⊆ y.seen) :
    Tagged y.net s (replay g qs c s) (y.net.materialize s) := by
  have graph := log.graph
  subst g
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := y.net.dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub)
      by_cases event : ∃ i ∈ s, s = y.net.dag.atEvent i
      · obtain ⟨i, hi, rfl⟩ := event
        rw [y.net.dag.prior_event] at prev
        rw [replay_event, Network.at_event]
        exact prev.apply log (sub hi)
      · have fork : y.net.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
        rw [Network.at_fork fork, replay, dite_eq_left hs]
        exact prev.merge log (materialize_indexed y.honest (lt.1.trans sub)).unique sub
    · refine ⟨log.replay_tied hc sub, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact CurrentVersions.blank (by trivial) (by trivial)

theorem Aligned.tagged (log : Aligned y g qs) (hc : c ∈ y.seen) :
    Tagged y.net (y.net.dag.past c) (stamp g qs c) (y.net.materialize (y.net.dag.past c)) := by
  have graph := log.graph
  subst g
  exact log.replay_tagged hc (y.closed _ hc)

end Proofs.BeeKEM.Security.Live.Roster
