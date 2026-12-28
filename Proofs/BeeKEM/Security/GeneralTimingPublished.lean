module

public import Proofs.BeeKEM.Security.GeneralTimingRecovery
public import Proofs.BeeKEM.Security.GeneralRecoveryChoose

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k c d e r : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x u : User m} {s : View} {i j : Slot q}

namespace AtLeak

variable (atLeak : AtLeak g qs x s front back r)

include atLeak

theorem prior_update (point : Checkpoint qs d) (pub : IsUpdate front d) : d < r :=
  pub.elim fun a issued ↦ atLeak.earlier a d issued point.2.1

theorem prior_challenge (point : Checkpoint qs d) (asked : Asked front d) : d < r :=
  asked.elim fun a h ↦ h.elim fun ctr challenge ↦
    atLeak.requested a ctr d challenge point.2.1

theorem published (pt : Checkpoint qs d) : IsUpdate front d ↔ d < r :=
  ⟨atLeak.prior_update pt, fun lt ↦ pt.2.2.elim fun a up ↦
    ⟨a, (atLeak.sent_iff pt.2.1 up).mpr lt⟩⟩

theorem viewed (log : Actual g qs) (point : Checkpoint qs d) (before : d < r) :
    Received g qs x s d := by
  intro l mem up
  have pos := (log.event point.2.1 point.2.2).pos l mem
  have le := (Finset.mem_insert.mp mem).elim Eq.le (fun old ↦ (g.ranked old).le)
  exact (atLeak.seen_iff pos up).mpr (le.trans_lt before)

theorem settled (before : d < r) : ¬ Restored g qs x s d :=
  fun h ↦ before.not_ge (atLeak.restored_view h).1

theorem published_gap (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (before : d < r) (seen : ∃ o ∈ s, IsUpdate qs o) :
    counter qs (g.atEvent d) x + k ≤ counter qs s x := by
  have le := (log.counter_le_iff (log.toActual.event point.2.1 point.2.2)
    (log.toActual.snapshot atLeak.leak)).mpr (atLeak.viewed log.toActual point before)
  exact (point.gap log safe atLeak.leak seen).resolve_left le.not_gt

theorem published_rotation (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (before : d < r)
    (old : e ∈ g.atEvent d) (up : Query.update x e ∈ qs) :
    e ∈ s ∧ k ≤ Scan.issuedAfter qs s x e := by
  have seen := atLeak.viewed log.toActual point before e old up
  exact ⟨seen, covered_row log safe atLeak.leak seen up point old (atLeak.settled before)⟩

theorem published_rows (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) (before : i.val+1 < r)
    (marked : (rosterLeast g qs i).row j = true)
    (up : Query.update x (j.val+1) ∈ qs) :
    j.val+1 ∈ s ∧ k ≤ Scan.issuedAfter qs s x (j.val+1) :=
  atLeak.published_rotation log safe point before (rosterLeast_row.mp marked).in_view up

theorem published_initial (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs d) (before : d < r)
    (seen : ∃ o ∈ s, IsUpdate qs o) (joins : JoinsBefore g qs d s x) :
    k ≤ Scan.later qs s x (Scan.lastAdd qs s x) :=
  covered_leaf log safe atLeak.leak seen point joins (atLeak.settled before)

theorem row_after (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) (path : RosterDepends g qs i j)
    (up : Query.update x (j.val+1) ∈ qs) (seen : j.val+1 ∈ s)
    (count : ∀ e, nextRotation x back = some e → e ∈ g.atEvent (i.val+1) →
      s ⊆ g.past e → r ≤ e → s ⊆ g.past (i.val+1) →
      IsUpdate back (i.val+1) → Asked back (i.val+1) →
      k ≤ Scan.issuedAfter qs s x (j.val+1)) :
    k ≤ Scan.issuedAfter qs s x (j.val+1) := by
  by_cases pending : PendingRow g qs x s (j.val+1)
  · have restored := pending _ point path.in_view
    obtain ⟨published, requested⟩ := atLeak.restored_later restored point
    have whole := (atLeak.restored_view restored).2
    obtain ⟨e, first, prior⟩ := restored
    obtain ⟨after, sub⟩ := atLeak.recovery_view (firstRecovery_spec first)
    exact count e (atLeak.first_eq.symm.trans first) prior sub after whole published requested
  · unfold PendingRow at pending
    push Not at pending
    obtain ⟨d, scored, old, late⟩ := pending
    exact covered_row log safe atLeak.leak seen up scored old late

end AtLeak

theorem Timeline.published_rows (time : Timeline g qs) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (split : qs = front ++ Query.compromise x s :: back)
    (prior : IsUpdate front (i.val+1) ∨ Asked front (i.val+1))
    (marked : (rosterLeast g qs i).row j = true)
    (up : Query.update x (j.val+1) ∈ qs) :
    j.val+1 ∈ s ∧ k ≤ Scan.issuedAfter qs s x (j.val+1) := by
  obtain ⟨cut, moment⟩ := time front x s back split
  have atLeak : AtLeak g qs x s front back cut := ⟨moment, split⟩
  have before := prior.elim (atLeak.prior_update point) (atLeak.prior_challenge point)
  exact atLeak.published_rows log safe point before marked up

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
