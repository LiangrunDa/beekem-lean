module

public import Proofs.BeeKEM.Security.GeneralRecoveryObserved

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Timing

variable {m q k r : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

theorem combined_issue :
    r ∈ Scan.selectedIssues (combined q g qs) qs x s ↔
      ∃ i : Slot q, Checkpoint qs (i.val+1) ∧
        r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s := by
  constructor
  · intro mem
    rcases Scan.mem_selectedIssues.mp mem with ⟨init, eq⟩ | ⟨j, row, seen, up, eq⟩
    · obtain ⟨a, target, need⟩ := combined_initial.mp init
      exact ⟨a, target, Scan.mem_selectedIssues.mpr (.inl ⟨rosterLeast_initial.mpr need, eq⟩)⟩
    · obtain ⟨a, target, path⟩ := combined_row.mp row
      exact ⟨a, target, Scan.mem_selectedIssues.mpr
        (.inr ⟨j, rosterLeast_row.mpr path, seen, up, eq⟩)⟩
  · rintro ⟨a, point, mem⟩
    apply Scan.mem_selectedIssues.mpr
    rcases Scan.mem_selectedIssues.mp mem with ⟨init, eq⟩ | ⟨j, row, seen, up, eq⟩
    · exact .inl ⟨combined_initial.mpr ⟨a, point, rosterLeast_initial.mp init⟩, eq⟩
    · exact .inr ⟨j, combined_row.mpr ⟨a, point, rosterLeast_row.mp row⟩, seen, up, eq⟩

theorem combined_last (point : Checkpoint qs (i.val+1))
    (mem : Scan.lastSelected (combined q g qs) qs x s ∈
      Scan.selectedIssues (rosterLeast g qs i) qs x s) :
    Scan.lastSelected (rosterLeast g qs i) qs x s =
      Scan.lastSelected (combined q g qs) qs x s := by
  refine le_antisymm (Scan.lastSelected_le ?_) (Scan.le_lastSelected mem)
  exact fun _ seen ↦ Scan.le_lastSelected (combined_issue.mpr ⟨i, point, seen⟩)

namespace Timing

def ParentReview (g : DAG) (qs : List (Query (User m))) (k : Nat)
    (i : Slot q) (x : User m) (s : View) (r : Nat) : Prop :=
  0 < k →
    (RosterNeeds g qs i x → r = Scan.lastAdd qs s x →
      (∃ o ∈ s, IsUpdate qs o) ∧
        (Rejoined g qs x s → PendingLeaf g qs x s → k ≤ Scan.issuedAfter qs s x r)) ∧
    ∀ e, firstRecovery g qs x s = some e → e ∈ g.atEvent (i.val+1) →
      ∀ j, RosterDepends g qs i j → ¬ Asked qs (j.val+1) → e ∉ g.atEvent (j.val+1) →
        ∀ l, RosterRow g qs j l → l.val+1 ∈ s → Query.update x (l.val+1) ∈ qs →
          r = l.val+1 → PastAll g qs s r → PendingRow g qs x s r →
            k ≤ Scan.issuedAfter qs s x r

theorem ParentReview.of_review (ok : Review g qs k i)
    (leak : Query.compromise x s ∈ qs) : ParentReview g qs k i x s r := by
  intro pos
  obtain ⟨init, rows⟩ := ok x s leak pos
  constructor
  · rintro need rfl
    obtain ⟨seen, done⟩ := init need
    exact ⟨seen, fun _ pending ↦ (done pending).trans Scan.later_le⟩
  · rintro e found mem j path unasked absent l edge seen up rfl _ pending
    exact rows e found mem j path unasked absent l edge seen up pending

theorem ParentReview.bound (ok : ParentReview g qs k i x s r) (log : EntryLog g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs (i.val+1))
    (used : r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s) :
    k ≤ Scan.issuedAfter qs s x r := by
  by_cases pos : 0 < k
  · by_cases found : Suffix g qs x s r
    · exact found.bound safe leak (log.closed x s leak)
    obtain ⟨init, rows⟩ := ok pos
    rcases Scan.mem_selectedIssues.mp used with ⟨marked, rfl⟩ | ⟨l, marked, seen, up, rfl⟩
    · obtain ⟨seen, check⟩ := init (rosterLeast_initial.mp marked) rfl
      exact check (rejoined_of_missing log.toActual leak found)
        (pending_leaf_of_missing log safe leak seen found)
    · have pending := pending_row_of_missing log safe leak seen up found
      obtain ⟨e, first, mem, j, path, edge, unasked, missed⟩ :=
        pending.parent log.toActual point (rosterLeast_row.mp marked) seen up
      exact rows e first mem j path unasked missed l edge seen up rfl
        (past_of_missing log leak seen up found) pending
  · exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)

def Choose (g : DAG) (qs : List (Query (User m)))
    (test : Slot q → User m → View → Nat → Prop) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (Scan.selectedIssues (combined q g qs) qs x s).Nonempty →
    let r := Scan.lastSelected (combined q g qs) qs x s
    Suffix g qs x s r ∨ ∃ i, Checkpoint qs (i.val+1) ∧
      r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s ∧ test i x s r

variable {test other : Slot q → User m → View → Nat → Prop}

theorem Choose.of_all
    (all : ∀ i x s r, Checkpoint qs (i.val+1) → Query.compromise x s ∈ qs →
      r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s → test i x s r) :
    Choose g qs test := by
  intro b v leak used
  obtain ⟨a, point, mem⟩ := combined_issue.mp (Scan.lastSelected_mem used)
  exact .inr ⟨a, point, mem, all a b v _ point leak mem⟩

theorem Choose.mono (ok : Choose g qs test)
    (imp : ∀ i x s r, Checkpoint qs (i.val+1) → Query.compromise x s ∈ qs →
      r ∈ Scan.selectedIssues (rosterLeast g qs i) qs x s → test i x s r → other i x s r) :
    Choose g qs other := by
  intro b v leak used
  rcases ok b v leak used with suffix | ⟨a, point, mem, tested⟩
  · exact .inl suffix
  · exact .inr ⟨a, point, mem, imp a b v _ point leak mem tested⟩

theorem Choose.wallet (ok : Choose (q := q) g qs (ParentReview g qs k))
    (log : EntryLog g qs) (safe : BeePred g k qs) :
    (combined q g qs).OutsideWallet qs k := by
  apply Scan.lastSelected_iff.mpr
  intro b v leak used
  rcases ok b v leak used with suffix | ⟨a, point, mem, tested⟩
  · exact suffix.bound safe leak (log.closed b v leak)
  · exact tested.bound log safe leak point mem

theorem choose_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    Choose (q := q) g qs (ParentReview g qs k) ↔ (combined q g qs).OutsideWallet qs k :=
  ⟨fun ok ↦ ok.wallet log safe, fun clear ↦ Choose.of_all fun i _ _ _ point leak _ ↦
    ParentReview.of_review ((combined_iff_review log safe).mp clear i point) leak⟩

end Timing

theorem Lottery.clear_iff_choose {t : Transcript (User m)} (log : EntryLog t.dag t.log) :
    Lottery.clear q k t = true ↔ (Game.Accept k true t →
      Choose (q := q) t.dag t.log (ParentReview t.dag t.log k)) := by
  rw [Lottery.clear_iff_combined]
  exact forall_congr' fun score ↦ (choose_iff log score.1).symm

end Proofs.BeeKEM.Security.Live.Wide.Select
