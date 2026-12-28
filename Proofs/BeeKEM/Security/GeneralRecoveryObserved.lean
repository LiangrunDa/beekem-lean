module

public import Proofs.BeeKEM.Security.GeneralRecoveryLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r d : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

namespace Timing

def Observed (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (M.initial x = true → ∃ d, Checkpoint qs d ∧ d ∈ s ∧
      ∀ j ∈ s, Query.update x j ∈ qs → d ∈ g.past j → Scan.lastAdd qs s x < j) ∧
    ∀ j, M.row j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
      ∃ d, Checkpoint qs d ∧ d ∈ s ∧ d ∉ g.past (j.val+1)

theorem Observed.review (h : Observed M g qs) : LastReview M g qs k := by
  intro b v leak _
  obtain ⟨init, rows⟩ := h b v leak
  constructor
  · intro marked _
    obtain ⟨c, point, seen, noAdd⟩ := init marked
    refine ⟨⟨c, seen, point.2.2⟩, fun rejoined _ ↦ ?_⟩
    obtain ⟨j, mem, up, late, le⟩ := rejoined c point seen
    exact (le.not_gt (noAdd j mem up late)).elim
  · intro j marked mem up _ past _
    obtain ⟨c, point, seen, after⟩ := rows j marked mem up
    exact (after (past c point seen)).elim

theorem Observed.uniform (h : Observed M g qs) (log : EntryLog g qs) :
    M.UniformWallet g qs :=
  fun _ safe ↦ h.review.wallet log safe

def Through (qs : List (Query (User m))) (s : View) (r : Nat) : Prop :=
  ∃ d, Checkpoint qs d ∧ d ∈ s ∧ r ≤ d

theorem Through.mono (seen : Through qs s r) (le : d ≤ r) : Through qs s d := by
  obtain ⟨c, asked, mem, bound⟩ := seen
  exact ⟨c, asked, mem, le.trans bound⟩

theorem Through.initial (seen : Through qs s r) (log : Actual g qs)
    (leak : Query.compromise x s ∈ qs)
    (order : JoinedFirst qs x ∨ Scan.lastAdd qs s x ≤ r) :
    ∃ d, Checkpoint qs d ∧ d ∈ s ∧
      ∀ j ∈ s, Query.update x j ∈ qs → d ∈ g.past j → Scan.lastAdd qs s x < j := by
  obtain ⟨c, point, mem, bound⟩ := seen
  refine ⟨c, point, mem, fun j active up before ↦ ?_⟩
  rcases order with enrolled | earlier
  · have positive := log.positive x s leak
    exact (Scan.lastAdd_lt (positive _ active)).mpr (enrolled.in_order positive _ active up)
  · exact earlier.trans_lt (bound.trans_lt (g.ranked before))

theorem Through.row (seen : Through qs s r) (le : d ≤ r) (g : DAG) :
    ∃ c, Checkpoint qs c ∧ c ∈ s ∧ c ∉ g.past d := by
  obtain ⟨c, point, mem, bound⟩ := seen.mono le
  exact ⟨c, point, mem, fun old ↦ bound.not_gt (g.ranked old)⟩

def ReceivedLater (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (Scan.selectedIssues (rosterLeast g qs i) qs x s).Nonempty →
      Through qs s (i.val+1) ∧
      (RosterNeeds g qs i x → JoinedFirst qs x ∨ Through qs s (Scan.lastAdd qs s x))

theorem ReceivedLater.observed (h : ReceivedLater g qs i) (log : Actual g qs) :
    Observed (rosterLeast g qs i) g qs := by
  intro b v leak
  constructor
  · intro marked
    obtain ⟨seen, before⟩ := h b v leak
      ⟨_, Scan.mem_selectedIssues.mpr (.inl ⟨marked, rfl⟩)⟩
    rcases before (rosterLeast_initial.mp marked) with first | later
    · exact seen.initial log leak (.inl first)
    · exact later.initial log leak (.inr le_rfl)
  · intro j marked mem up
    have seen := (h b v leak
      ⟨_, Scan.mem_selectedIssues.mpr (.inr ⟨j, marked, mem, up, rfl⟩)⟩).1
    exact seen.row ((Finset.mem_insert.mp (rosterLeast_row.mp marked).in_view).elim
      Eq.le (fun before ↦ (g.ranked before).le)) g

theorem ReceivedLater.review (h : ReceivedLater g qs i) (log : EntryLog g qs)
    (safe : BeePred g k qs) : Review g qs k i :=
  review_of_wallet ((h.observed log.toActual).uniform log k safe)

def LastSeen (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → ∀ d, Checkpoint qs d → Through qs s d

theorem LastSeen.later (h : LastSeen qs) (point : Checkpoint qs (i.val+1))
    (order : ∀ x s, Query.compromise x s ∈ qs → RosterNeeds g qs i x →
      JoinedFirst qs x ∨ Through qs s (Scan.lastAdd qs s x)) :
    ReceivedLater g qs i :=
  fun b v leak _ ↦ ⟨h b v leak _ point, order b v leak⟩

theorem LastSeen.of_last
    (h : ∀ x s, Query.compromise x s ∈ qs → ∀ d, Checkpoint qs d →
      (∀ u, Checkpoint qs u → u ≤ d) → d ∈ s) : LastSeen qs := by
  intro b v leak c point
  have mem := Scan.mem_points.mpr point
  have used : (Scan.points qs).Nonempty := ⟨c, mem⟩
  have top := Scan.mem_points.mp ((Scan.points qs).max'_mem used)
  exact ⟨_, top, h b v leak _ top (fun _ p ↦ (Scan.points qs).le_max' _ (Scan.mem_points.mpr p)),
    (Scan.points qs).le_max' c mem⟩

theorem LastSeen.last (h : LastSeen qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs d) (top : ∀ c, Checkpoint qs c → c ≤ d) : d ∈ s := by
  obtain ⟨c, pc, mem, bound⟩ := h x s leak d point
  exact le_antisymm bound (top c pc) ▸ mem

end Timing

open Timing

namespace Lottery

variable {t : Transcript (User m)}

theorem clear_iff_lastReview (log : EntryLog t.dag t.log) :
    clear q k t = true ↔ (Game.Accept k true t →
      LastReview (combined q t.dag t.log) t.dag t.log k) := by
  rw [clear_iff_combined]
  exact forall_congr' fun score ↦ (lastReview_iff log score.1).symm

theorem clear_of_observed (log : EntryLog t.dag t.log)
    (h : Game.Accept k true t → Observed (combined q t.dag t.log) t.dag t.log) :
    clear q k t = true :=
  (clear_iff_lastReview log).mpr fun score ↦ (h score).review

theorem clear_of_later (log : EntryLog t.dag t.log)
    (h : ∀ i : Slot q, Screen.Accept k i.val t → ReceivedLater t.dag t.log i) :
    clear q k t = true :=
  (clear_iff_review log).mpr fun i score ↦ (h i score).review log score.1.1

theorem clear_of_lastSeen (log : EntryLog t.dag t.log) (h : LastSeen t.log)
    (order : ∀ x s, Query.compromise x s ∈ t.log → (combined q t.dag t.log).initial x = true →
      JoinedFirst t.log x ∨ Through t.log s (Scan.lastAdd t.log s x)) :
    clear q k t = true := by
  apply clear_of_later log
  intro i score
  have point : Checkpoint t.log (i.val+1) := ⟨score.2.1, Nat.succ_pos _, score.2.2⟩
  exact h.later point fun b v leak need ↦ order b v leak (combined_initial.mpr ⟨i, point, need⟩)

theorem clear_of_lastSeen_once (log : EntryLog t.dag t.log) (h : LastSeen t.log)
    (order : ∀ x s, Query.compromise x s ∈ t.log → (combined q t.dag t.log).initial x = true →
      Once t.log x) : clear q k t = true :=
  clear_of_lastSeen log h fun b v leak mark ↦ .inl ((order b v leak mark).joined_first log)

end Lottery

end Proofs.BeeKEM.Security.Live.Wide.Select
