module

public import Proofs.BeeKEM.Security.CommonIntervalRefresh
public import Proofs.BeeKEM.Security.GeneralRecoverySuffix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

variable {m q k d : Nat} {g : DAG} {qs : List (Query (User m))}
  {lo hi : Slot q} {x : User m} {u : Option (User m)} {s : View}

def Released (g : DAG) (qs : List (Query (User m))) (u : Option (User m)) (lo hi : Slot q) :
    Prop :=
  ∀ b v, Query.compromise b v ∈ qs →
    (some b ≠ u → ∃ c, Timing.Checkpoint qs c ∧ Select.Interval.Delivered qs c b v) ∧
    ∀ j : Slot q, lo ≤ j → j ≤ hi → j.val+1 ∈ v → Query.update b (j.val+1) ∈ qs →
      ∃ c, Timing.Checkpoint qs c ∧ c ∈ v ∧ c ∉ g.past (j.val+1)

theorem suffix_initial (log : Timing.Actual g qs) (leak : Query.compromise x s ∈ qs)
    (pt : Timing.Checkpoint qs d) (received : Select.Interval.Delivered qs d x s) :
    Timing.Suffix g qs x s (Scan.lastAdd qs s x) := by
  apply Timing.Suffix.of_received pt received.1 (log.closed _ _ leak)
  intro j mem up earlier prior
  exact earlier.not_gt ((Scan.lastAdd_lt (log.positive x s leak j mem)).mpr
    (fun e seen a add ↦ received.2 a e j seen mem add up (g.ranked prior)))

theorem suffix_rotation {r : Nat} (log : Timing.Actual g qs)
    (leak : Query.compromise x s ∈ qs) (seen : r ∈ s) (up : Query.update x r ∈ qs)
    (pt : Timing.Checkpoint qs d) (received : d ∈ s) (order : d ∉ g.past r) :
    Timing.Suffix g qs x s r := by
  apply Timing.Suffix.of_received pt received (log.closed _ _ leak)
  intro j mem rot earlier prior
  apply order
  rcases log.order x s leak r seen up j mem rot with late | before
  · rcases Finset.mem_insert.mp late with rfl | old
    · exact prior
    · exact (earlier.not_gt (g.ranked old)).elim
  · exact before_of_before_at prior before

theorem Released.bySuffix (ok : Released g qs u lo hi) (le : lo ≤ hi)
    (log : Timing.Actual g qs) : Timing.BySuffix (Select.Interval.mask u lo hi) g qs := by
  intro b v leak used
  obtain ⟨init, rows⟩ := ok b v leak
  rcases Scan.mem_selectedIssues.mp (Scan.lastSelected_mem used) with
    ⟨marked, eq⟩ | ⟨j, marked, seen, up, eq⟩
  · obtain ⟨c, pt, received⟩ := init (of_decide_eq_true marked)
    rw [eq]
    exact suffix_initial log leak pt received
  · obtain ⟨left, right⟩ := (Select.Interval.row_iff le).mp marked
    obtain ⟨c, pt, received, order⟩ := rows j left right seen up
    rw [eq]
    exact suffix_rotation log leak seen up pt received order

theorem Released.outsideWallet (ok : Released g qs u lo hi) (le : lo ≤ hi)
    (log : Timing.Actual g qs) (safe : BeePred g k qs) :
    (Select.Interval.mask u lo hi).OutsideWallet qs k :=
  (ok.bySuffix le log).uniform log k safe

theorem Released.of_views
    (views : ∀ b v, Query.compromise b v ∈ qs →
      (some b = u ∧ Select.Interval.Before qs (lo.val+1) b v) ∨
      ∃ c, Timing.Checkpoint qs c ∧ Select.Interval.Delivered qs c b v ∧
        ∀ j : Slot q, lo ≤ j → j ≤ hi → j.val+1 ∈ v → Query.update b (j.val+1) ∈ qs →
          j.val+1 ≤ c) : Released g qs u lo hi := by
  intro b v leak
  rcases views b v leak with ⟨omitUser, prior⟩ | ⟨c, pt, recv, ub⟩
  · refine ⟨fun h ↦ (h omitUser).elim, ?_⟩
    exact fun j left _ seen up ↦ ((prior _ seen up).not_ge (Nat.succ_le_succ left)).elim
  · exact ⟨fun _ ↦ ⟨c, pt, recv⟩, fun j left right seen up ↦
      ⟨c, pt, recv.1, fun earlier ↦ (g.ranked earlier).not_ge (ub j left right seen up)⟩⟩

theorem Released.of_recovery (pt : Timing.Checkpoint qs (hi.val+1))
    (r : Select.Interval.Recovery g qs lo hi x) :
    Released g qs (some x) lo hi := by
  apply of_views
  intro b v leak
  rcases r.snapshots b v leak with recv | ⟨eq, early⟩
  · exact .inr ⟨_, pt, recv, fun _ _ right _ _ ↦ Nat.succ_le_succ right⟩
  · exact .inl ⟨congrArg some eq, early⟩

theorem Released.of_late (pt : Timing.Checkpoint qs (hi.val+1))
    (late : Select.Interval.Late qs (hi.val+1)) :
    Released g qs none 0 hi :=
  of_views fun _ _ leak ↦ .inr ⟨_, pt, late _ _ leak, fun _ _ right _ _ ↦
    Nat.succ_le_succ right⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
