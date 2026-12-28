module

public import Proofs.BeeKEM.Security.GeneralRosterKeys

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {s : View} {c idx : Nat} {x : U} {p : P.PK}

namespace Aligned

theorem replay_tied (log : Aligned y g qs) (hc : c ∈ y.seen) (sub : s ⊆ y.seen) :
    Tied y.net s (replay g qs c s) (y.net.materialize s) := by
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
        exact prev.merge log sub
    · intro x
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start, replay]
      by_cases own : x = y.net.creator
      · subst x
        simp [start, log.creator hc, Tree.key, Tree.createGroup, Key, Network.issued,
          Network.personal]
      · simp [start, log.creator hc, Tree.key, Tree.createGroup, Key, own, Ne.symm own]

theorem tied (log : Aligned y g qs) (hc : c ∈ y.seen) :
    Tied y.net (y.net.dag.past c) (stamp g qs c) (y.net.materialize (y.net.dag.past c)) := by
  have graph := log.graph
  subst g
  exact log.replay_tied hc (y.closed c hc)

theorem active_iff (log : Aligned y g qs) (hc : c ∈ y.seen) :
    active g qs c x = true ↔ (y.net.materialize (y.net.dag.past c)).Member x := by
  rw [active, Option.isSome_iff_ne_none, ne_eq, (log.tied hc).none_iff]
  exact Option.ne_none_iff_exists'

theorem entry_eq (log : Aligned y g qs) (issued : idx ∈ y.net.issued s x) (sub : s ⊆ y.seen) :
    Roster.entry qs idx = Archive.entry y.net idx := by
  cases idx with
  | zero => rfl
  | succ i =>
    have mem := sub (issued_succ_iff.mp issued).1
    rw [Roster.entry, log.event mem, Archive.entry, Network.isUpdate, (y.honest _ mem).2]
    cases y.ops i <;> rfl

theorem source_of_leaf (log : Aligned y g qs) (hc : c ∈ y.seen)
    (leaf : (y.net.materialize (y.net.dag.past c)).key x = some p) :
    ∃ idx ∈ y.net.issued (y.net.dag.past c) x, y.net.personal x idx = some p ∧
      source g qs c x = some (Archive.entry y.net idx) := by
  obtain ⟨n, issued, key, label⟩ := (log.tied hc).label leaf
  exact ⟨n, issued, key, by rw [source, label, Option.map_some, log.entry_eq issued (y.closed _ hc)]⟩

theorem source_none (log : Aligned y g qs) (hc : c ∈ y.seen) :
    source g qs c x = none ↔ ¬ (y.net.materialize (y.net.dag.past c)).Member x := by
  rw [← log.active_iff hc, active, source]
  cases stamp g qs c x <;> simp

end Aligned
end Proofs.BeeKEM.Security.Live.Roster
