module

public import Proofs.BeeKEM.Security.GeneralRecoveryAutomatic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k r c o : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

def SeenByUpdate (g : DAG) (qs : List (Query (User m))) (s : View) (c : Nat) : Prop :=
  ∃ d ∈ s, IsUpdate qs d ∧ c ∈ g.atEvent d

def Branch (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (r c : Nat) : Prop :=
  (SeenByUpdate g qs s c ∧
    ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → c ∉ g.past j) ∨
  (¬ Early g qs c s ∧ ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → j ∈ g.atEvent c)

theorem SeenByUpdate.separate (seen : SeenByUpdate g qs s c) : ¬ Early g qs c s := by
  obtain ⟨d, mem, up, old⟩ := seen
  exact fun early ↦ g.not_past c (before_of_at_before old (early d mem up))

theorem Branch.separate (side : Branch g qs x s r c) : ¬ Early g qs c s :=
  side.elim (fun h ↦ h.1.separate) And.left

theorem Branch.suffix (side : Branch g qs x s r c) (asked : Asked qs c)
    (closed : g.Closed s) : Suffix g qs x s r := by
  rcases side with ⟨⟨d, mem, up, old⟩, before⟩ | ⟨late, covered⟩
  · obtain ⟨u, frontier, prior⟩ := ctou_covers (g := g) mem up
    have earlier := g.event_subset (g.event_closed u) prior old
    refine ⟨c, asked, u, frontier, fun h ↦ g.not_past c (before_of_at_before earlier h), ?_⟩
    intro j hj
    obtain ⟨event, rot, split⟩ := mem_splitRows.mp hj
    rcases Finset.mem_insert.mp earlier with eq | strict
    · subst u
      rw [ite_eq_right (g.not_past c)] at split
      exact (split event).elim
    · rw [ite_eq_left strict] at split
      exact lt_of_not_ge fun le ↦ before j
        (g.event_subset closed (ctou_seen frontier).1 event) rot le split
  · exact Suffix.of_separate asked late closed covered

theorem SplitPair.prefix (pair : SplitPair g qs c x s o) (log : EntryLog g qs)
    (safe : BeePred g k qs) (pos : 0 < k)
    (after : ∀ j ∈ splitRows g qs c x o, r < j) :
    ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → j ∈ g.atEvent o := by
  obtain ⟨u, selected⟩ := Finset.card_pos.mp (pos.trans_le (pair.bound safe))
  obtain ⟨mem, up, _⟩ := mem_splitRows.mp selected
  have positive := log.positive x s pair.leaked
  obtain ⟨seen, event⟩ := ctou_seen pair.frontier
  have domain := log.toActual.event (positive o seen) event
  exact fun j old rot le ↦ log.prefix domain mem up (positive j old) rot
    (le.trans (after u selected).le)

theorem SplitPair.branch (pair : SplitPair g qs c x s o) (log : EntryLog g qs)
    (safe : BeePred g k qs) (pos : 0 < k)
    (after : ∀ j ∈ splitRows g qs c x o, r < j) : Branch g qs x s r c := by
  have cover := pair.prefix log safe pos after
  obtain ⟨seen, event⟩ := ctou_seen pair.frontier
  by_cases prior : c ∈ g.past o
  · refine .inl ⟨⟨o, seen, event, Finset.mem_insert_of_mem prior⟩, ?_⟩
    intro j old up le later
    exact le.not_gt (after j (mem_splitRows.mpr
      ⟨cover j old up le, up, by rw [ite_eq_left prior]; exact later⟩))
  · refine .inr ⟨fun early ↦ pair.separate (early o seen event), ?_⟩
    intro j old up le
    by_contra absent
    exact le.not_gt (after j (mem_splitRows.mpr
      ⟨cover j old up le, up, by rw [ite_eq_right prior]; exact absent⟩))

theorem suffix_iff_branch (log : EntryLog g qs) (safe : BeePred g k qs) (pos : 0 < k)
    (leak : Query.compromise x s ∈ qs) :
    Suffix g qs x s r ↔ ∃ d, Asked qs d ∧ Branch g qs x s r d := by
  constructor
  · rintro ⟨d, asked, u, frontier, sep, after⟩
    have pair : SplitPair g qs d x s u := ⟨asked, leak, frontier, sep⟩
    exact ⟨d, asked, pair.branch log safe pos after⟩
  · rintro ⟨d, asked, branch⟩
    exact branch.suffix asked (log.closed x s leak)

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
