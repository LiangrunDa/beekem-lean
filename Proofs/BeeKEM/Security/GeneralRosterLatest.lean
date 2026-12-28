module

public import Proofs.BeeKEM.Security.GeneralRosterActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {N : Network U P} {s : View} {c i n : Nat} {x : U} {p : P.PK}
  {z : Tags U}

theorem Aligned.step (log : Aligned y g qs) (hi : i ∈ y.seen)
    (value : push qs z i x = some n) :
    n = i+1 ∨ z x = some n ∧ ¬ (y.net.msg i).Rotates x := by
  rw [push, log.event hi] at value
  rw [(y.honest i hi).2]
  cases act : y.ops i with
  | add a b key =>
    simp only [act, erase] at value
    split_ifs at value
    · exact .inl (Option.some.inj value.symm)
    · exact .inr ⟨value, id⟩
  | remove a b =>
    simp only [act, erase] at value
    split_ifs at value
    exact .inr ⟨value, id⟩
  | update a τ =>
    simp only [act, erase] at value
    split_ifs at value
    · exact .inl (Option.some.inj value.symm)
    · rename_i miss
      refine .inr ⟨value, ?_⟩
      intro eq
      change x = a at eq
      subst x
      exact miss ⟨rfl, by rw [value]; simp⟩

theorem Aligned.retain (log : Aligned y g qs) (hi : i ∈ y.seen)
    (old : z x = some n) (norot : ¬ (y.net.msg i).Rotates x) (live : push qs z i x ≠ none) :
    push qs z i x = some n := by
  rw [push, log.event hi] at live ⊢
  rw [(y.honest i hi).2] at norot
  cases act : y.ops i with
  | add a b key =>
    by_cases eq : x = b
    · subst x
      simp [erase, old]
    · simp [erase, eq, old]
  | remove a b =>
    simp only [act, erase] at live
    simp only [erase]
    split
    · rename_i eq
      exact (live (ite_eq_left eq)).elim
    · exact old
  | update a τ =>
    rw [act, Action.send, Message.Rotates] at norot
    simp [erase, norot, old]

def Latest (N : Network U P) (s : View) (z : Tags U) : Prop :=
  ∀ x n, z x = some n → ∀ j ∈ s, (N.msg j).Rotates x → j+1 ≤ n

theorem Latest.one (h : Latest y.net s z) (log : Aligned y g qs)
    (hi : i ∈ y.seen) (earlier : ∀ j ∈ s, j < i) :
    Latest y.net (insert i s) (push qs z i) := by
  intro a idx value j hj rot
  rcases log.step hi value with rfl | ⟨old, norot⟩
  · rcases Finset.mem_insert.mp hj with rfl | mem
    · exact le_rfl
    · exact Nat.succ_le_succ (earlier _ mem).le
  · rcases Finset.mem_insert.mp hj with rfl | mem
    · exact (norot rot).elim
    · exact h _ _ old _ mem rot

theorem Latest.pass (h : Latest y.net s z) (log : Aligned y g qs) (ids : List Nat)
    (part : ∀ i ∈ ids, i ∈ y.seen) (order : ids.Pairwise (· < ·))
    (before : ∀ e ∈ s, ∀ i ∈ ids, e < i) :
    Latest y.net (s ∪ ids.toFinset) (Roster.pass qs z ids) := by
  induction ids generalizing s z with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty]
    exact h
  | cons i ids ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp order
    have next := h.one log (part i List.mem_cons_self) (fun e he ↦ before e he i List.mem_cons_self)
    have sets : s ∪ (i :: ids).toFinset = insert i s ∪ ids.toFinset := by ext; simp
    rw [sets]
    apply ih next (fun _ hj ↦ part _ (List.mem_cons_of_mem _ hj)) later
    intro e he j hj
    exact (Finset.mem_insert.mp he).elim (fun eq ↦ eq.symm ▸ first j hj)
      (fun old ↦ before e old j (List.mem_cons_of_mem _ hj))

theorem Latest.merge (h : Latest y.net (y.net.dag.prior s) z) (log : Aligned y g qs)
    (sub : s ⊆ y.seen) :
    Latest y.net s (batch qs z (y.net.dag.batch s).sort) := by
  have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
    fun _ hi ↦ sub (y.net.dag.batch_sub _ ((Finset.mem_sort _).mp hi))
  have prev := h.pass log _ part (y.net.dag.batch s).sortedLT_sort.pairwise
    (fun _ he _ hj ↦ y.net.dag.ranked (y.net.dag.before_batch he ((Finset.mem_sort _).mp hj)))
  rw [Finset.sort_toFinset, y.net.dag.partition] at prev
  intro a idx value
  simp only [batch] at value
  split at value
  · contradiction
  · exact prev _ _ value

theorem Aligned.replay_latest (log : Aligned y g qs) (c : Nat) (sub : s ⊆ y.seen) :
    Latest y.net s (replay g qs c s) := by
  have graph := log.graph
  subst g
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [replay]
    split
    · rename_i ne
      have lt := y.net.dag.prior_lt ne
      exact (ih _ lt (lt.1.trans sub)).merge log sub
    · rename_i empty
      intro a idx value j mem
      exact (empty ⟨j, mem⟩).elim

theorem Aligned.latest (log : Aligned y g qs) (hc : c ∈ y.seen) :
    Latest y.net (y.net.dag.past c) (stamp g qs c) := by
  have graph := log.graph
  subst g
  exact log.replay_latest _ (y.closed c hc)

theorem Aligned.current_index (log : Aligned y g qs) (hc : c ∈ y.seen)
    (leaf : (y.net.materialize (y.net.dag.past c)).key x = some p) :
    ∃ idx, CurrentIndex y.net (y.net.dag.past c) x p idx ∧
      source g qs c x = some (Archive.entry y.net idx) := by
  obtain ⟨idx, issued, key, label⟩ := (log.tied hc).label leaf
  exact ⟨idx, ⟨issued, key, log.latest hc x idx label⟩,
    by rw [source, label, Option.map_some, log.entry_eq issued (y.closed _ hc)]⟩

end Proofs.BeeKEM.Security.Live.Roster
