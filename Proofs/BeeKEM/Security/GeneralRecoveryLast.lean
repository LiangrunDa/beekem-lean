module

public import Proofs.BeeKEM.Security.GeneralRecoverySuffix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k r c : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

def PastAll (g : DAG) (qs : List (Query (User m))) (s : View) (r : Nat) : Prop :=
  ∀ d, Checkpoint qs d → d ∈ s → d ∈ g.past r

def Rejoined (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) : Prop :=
  ∀ d, Checkpoint qs d → d ∈ s →
    ∃ j ∈ s, Query.update x j ∈ qs ∧ d ∈ g.past j ∧ j ≤ Scan.lastAdd qs s x

theorem past_of_missing (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (seen : r ∈ s) (up : Query.update x r ∈ qs) (miss : ¬ Suffix g qs x s r) :
    PastAll g qs s r := by
  intro d point received
  by_contra late
  apply miss
  apply Suffix.of_received point received (log.closed x s leak)
  intro j mem rot le before
  have old := log.prefix (log.toActual.event (log.positive x s leak _ seen) ⟨x, up⟩)
    (Finset.mem_insert_self ..) up (log.positive x s leak _ mem) rot le
  exact late (before_of_before_at before old)

theorem rejoined_of_missing (log : Actual g qs) (leak : Query.compromise x s ∈ qs)
    (miss : ¬ Suffix g qs x s (Scan.lastAdd qs s x)) : Rejoined g qs x s := by
  intro d point received
  by_contra absent
  exact miss (Suffix.of_received point received (log.closed x s leak)
    fun j mem rot le before ↦ absent ⟨j, mem, rot, before, le⟩)

theorem pending_row_of_missing (log : EntryLog g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (seen : r ∈ s) (up : Query.update x r ∈ qs)
    (miss : ¬ Suffix g qs x s r) : PendingRow g qs x s r := by
  intro d point old
  apply Early.first _ log safe point leak ⟨r, seen, x, up⟩
  exact of_not_not fun late ↦ miss (Suffix.of_updated log leak point late old up)

theorem pending_leaf_of_missing (log : EntryLog g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (seen : ∃ o ∈ s, IsUpdate qs o)
    (miss : ¬ Suffix g qs x s (Scan.lastAdd qs s x)) : PendingLeaf g qs x s := by
  intro d point joined
  apply Early.first _ log safe point leak seen
  exact of_not_not fun late ↦ miss (Suffix.of_join log.toActual leak point late joined)

def LastReview (M : Mask m q) (g : DAG) (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k →
    let r := Scan.lastSelected M qs x s
    (M.initial x = true → r = Scan.lastAdd qs s x → (∃ o ∈ s, IsUpdate qs o) ∧
      (Rejoined g qs x s → PendingLeaf g qs x s → k ≤ Scan.issuedAfter qs s x r)) ∧
    ∀ j, M.row j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs → r = j.val+1 →
      PastAll g qs s (j.val+1) → PendingRow g qs x s (j.val+1) →
        k ≤ Scan.issuedAfter qs s x r

theorem LastReview.wallet (ok : LastReview M g qs k) (log : EntryLog g qs)
    (safe : BeePred g k qs) : M.OutsideWallet qs k := by
  apply Scan.lastSelected_iff.mpr
  intro b v leak used
  by_cases pos : 0 < k
  · by_cases found : Suffix g qs b v (Scan.lastSelected M qs b v)
    · exact found.bound safe leak (log.closed b v leak)
    obtain ⟨init, rows⟩ := ok b v leak pos
    rcases Scan.mem_selectedIssues.mp (Scan.lastSelected_mem used) with ⟨marked, eq⟩ |
        ⟨j, marked, seen, up, eq⟩
    · obtain ⟨seen, check⟩ := init marked eq
      rw [eq] at found
      exact check (rejoined_of_missing log.toActual leak found)
        (pending_leaf_of_missing log safe leak seen found)
    · rw [eq] at found
      exact rows j marked seen up eq (past_of_missing log leak seen up found)
        (pending_row_of_missing log safe leak seen up found)
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

theorem lastReview_of_wallet (ok : M.OutsideWallet qs k) : LastReview M g qs k := by
  intro b v leak pos
  obtain ⟨init, rows⟩ := ok b v leak
  refine ⟨fun marked eq ↦ ⟨seen_of_later pos (init marked), fun _ _ ↦ ?_⟩, ?_⟩
  · rw [eq, Scan.after_adds]
    exact init marked
  · intro j marked seen up eq _ _
    rw [eq]
    exact rows j marked seen up

theorem lastReview_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    LastReview M g qs k ↔ M.OutsideWallet qs k :=
  ⟨fun ok ↦ ok.wallet log safe, lastReview_of_wallet⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
