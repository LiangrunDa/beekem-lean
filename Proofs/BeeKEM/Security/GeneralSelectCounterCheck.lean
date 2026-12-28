module

public import Proofs.BeeKEM.Security.GeneralSelectGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k d e : Nat} {g : DAG} {qs : List (Query (User m))}
  {x a : User m} {s : View} {i j : Slot q}

theorem EntryLog.gap_iff_after (log : EntryLog g qs) (domain : Positive g (g.atEvent d))
    (view : Positive g s) (last : Archive.LastRotation g qs d x e) (up : Query.update x e ∈ qs) :
    Gap k (counter qs (g.atEvent d) x) (counter qs s x) ↔
      (e ∈ s → k ≤ ((Security.rotations qs s x).filter (e < ·)).card) := by
  have iff := log.latest_seen domain view last up
  by_cases seen : e ∈ s
  · have eq := log.counter_split domain view last up seen
    simp only [Gap, seen, true_implies]
    omega
  · exact ⟨fun _ h ↦ (seen h).elim, fun _ ↦ .inl (lt_of_not_ge (mt iff.mpr seen))⟩

theorem InOrder.filter_eq (order : InOrder qs s x) (view : Positive g s) :
    (Security.rotations qs s x).filter (Scan.lastAdd qs s x < ·) =
      Security.rotations qs s x := by
  apply Finset.filter_eq_self.mpr
  intro j hj
  obtain ⟨seen, up⟩ := mem_rotations.mp hj
  exact (Scan.lastAdd_lt (view.pos j seen)).mpr (order j seen up)

theorem Actual.counter_edge (log : Actual g qs) (sent : Query.update a (j.val+1) ∈ qs)
    (ne : x ≠ a) (pos : 0 < counter qs (g.atEvent (j.val+1)) x) :
    ∃ l, RequiresRow g qs j l ∧ Query.update x (l.val+1) ∈ qs := by
  obtain ⟨e, up, last⟩ := latest_exists g pos
  have old : e ∈ g.past (j.val+1) := by
    rcases Finset.mem_insert.mp last.1 with eq | prior
    · subst e
      exact (ne (log.unique _ (Nat.succ_pos _) _ _ up sent)).elim
    · exact prior
  have positive := log.past _ (Nat.succ_pos _) ⟨a, sent⟩ e old
  have bound : e ≤ q+1 := (g.ranked old).le.trans (show j.val+1 ≤ q+1 from j.isLt)
  have number : (Repeated.slot q e).val+1 = e := by rw [Repeated.slot_val bound]; omega
  refine ⟨Repeated.slot q e, ?_⟩
  rw [RequiresRow, number]
  exact ⟨⟨a, x, sent, ne, old, up, last⟩, up⟩

def CounterCheck (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (NeedsInitial g qs i x → LeafOK g qs k x s ∨
      (InOrder qs s x ∧ Interval g qs k 0 x s)) ∧
    ∀ j, Depends g qs i j → ∀ a, Query.update a (j.val+1) ∈ qs → x ≠ a →
      0 < counter qs (g.atEvent (j.val+1)) x →
        Interval g qs k (counter qs (g.atEvent (j.val+1)) x) x s

theorem CounterCheck.covered (ok : CounterCheck g qs k i) (log : EntryLog g qs)
    (safe : BeePred g k qs) : Covered g qs k i := by
  intro x s leak _ j path
  obtain ⟨first, old⟩ := ok x s leak
  have view := log.toActual.snapshot leak
  constructor
  · intro need
    rcases first ⟨j, path, need⟩ with done | ⟨order, interval⟩
    · exact done
    · right
      rw [order.filter_eq view, ← counter_eq]
      have enough := (interval.gap log safe leak).resolve_left (Nat.not_lt_zero _)
      rwa [Nat.zero_add] at enough
  · intro _ l edge seen up
    obtain ⟨a, sent, ne⟩ := Direct.row_owner log.toActual edge up
    have domain := log.toActual.event (Nat.succ_pos _) ⟨a, sent⟩
    have last := log.toActual.latest edge up
    have count := old j path a sent ne (counter_pos.mpr ⟨_, last.1, up⟩)
    exact .inr ((log.gap_iff_after domain view last up).mp (count.gap log safe leak) seen)

theorem Counted.counterCheck (counts : Counted g qs k i) (log : EntryLog g qs) :
    CounterCheck g qs k i := by
  intro x s leak
  constructor
  · exact fun need ↦ .inl (.inr ((counts x s leak).1 need))
  · intro j path a sent ne pos
    obtain ⟨l, edge, up⟩ := log.toActual.counter_edge sent ne pos
    have domain := log.toActual.event (Nat.succ_pos _) ⟨a, sent⟩
    have view := log.toActual.snapshot leak
    have last := log.toActual.latest edge up
    exact .inl ((log.gap_iff_after domain view last up).mpr fun seen ↦
      (counts x s leak).2 l (path.tail edge) seen up)

theorem counterCheck_iff_timed (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) :
    CounterCheck g qs k i ↔ (least g qs i).Timed g qs k (i.val+1) :=
  ⟨fun h ↦ (h.covered log safe).timed log.toActual safe point.1,
    fun h ↦ (log.toActual.counted safe point.1 point.2.2 h).counterCheck log⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
