module

public import Proofs.BeeKEM.Security.GeneralSelectBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q d r : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s t : View} {i : Slot q}

theorem rank_eq : rank qs s x r = counter qs (s.filter (· ≤ r)) x := by
  have eq : counter qs (s.filter (· ≤ r)) x + Scan.later qs s x r = counter qs s x := by
    rw [counter_eq, counter_eq, Scan.later_eq, Nat.add_comm]
    have init : Security.rotations qs (s.filter (· ≤ r)) x =
        (Security.rotations qs s x).filter fun j ↦ ¬ r < j := by
      ext j
      simp only [mem_rotations, Finset.mem_filter, not_lt]
      tauto
    rw [init, Finset.card_filter_add_card_filter_not]
  exact Nat.add_right_cancel (rank_add.trans eq.symm)

theorem Positive.take (view : Positive g s) (r : Nat) : Positive g (s.filter (· ≤ r)) := by
  constructor
  · intro e he j prev
    obtain ⟨present, le⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨view.closed e present prev, (g.ranked prev).le.trans le⟩
  · exact fun _ mem ↦ view.pos _ (Finset.mem_filter.mp mem).1

theorem EntryLog.counter_le_iff (log : EntryLog g qs) (left : Positive g s)
    (right : Positive g t) :
    counter qs s x ≤ counter qs t x ↔ ∀ e ∈ s, Query.update x e ∈ qs → e ∈ t := by
  rw [← log.prefix_iff left right]
  exact ⟨fun sub _ seen up ↦ (mem_rotations.mp (sub (mem_rotations.mpr ⟨seen, up⟩))).1,
    fun all _ mem ↦ (mem_rotations.mp mem).elim fun seen up ↦
      mem_rotations.mpr ⟨all _ seen up, up⟩⟩

theorem EntryLog.rank_le_iff (log : EntryLog g qs) (left : Positive g s)
    (right : Positive g t) :
    rank qs s x r ≤ counter qs t x ↔ ∀ e ∈ s, Query.update x e ∈ qs → e ≤ r → e ∈ t := by
  rw [rank_eq, log.counter_le_iff (left.take r) right]
  exact ⟨fun all e mem up le ↦ all e (Finset.mem_filter.mpr ⟨mem, le⟩) up,
    fun all _ h up ↦ (Finset.mem_filter.mp h).elim fun mem le ↦ all _ mem up le⟩

theorem EntryLog.boundary_le_iff (log : EntryLog g qs) (left : Positive g s)
    (right : Positive g (g.atEvent d)) :
    rank qs s x (boundary g qs i x s) ≤ counter qs (g.atEvent d) x ↔
      (NeedsInitial g qs i x → JoinsBefore g qs d s x) ∧
      (∀ j, Depends g qs i j → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
        j.val+1 ∈ g.atEvent d) := by
  rw [log.rank_le_iff left right]
  constructor
  · intro all
    constructor
    · intro need e mem up missing j old a add
      have le := le_boundary (mem_boundaries.mpr
        (Or.inl ⟨need, rfl⟩) : Scan.lastAdd qs s x ∈ boundaries g qs i x s)
      have before := lt_of_not_ge fun he ↦ missing (all e mem up (he.trans le))
      exact (Scan.lastAdd_lt (left.pos e mem)).mp before j old a add
    · intro j path seen up
      exact all _ seen up (le_boundary (mem_boundaries.mpr (.inr ⟨j, path, seen, up, rfl⟩)))
  · rintro ⟨joins, held⟩ e mem up le
    by_cases used : (boundaries g qs i x s).Nonempty
    · rcases mem_boundaries.mp (boundary_mem used) with ⟨need, eq⟩ | ⟨j, path, seen, rot, eq⟩
      · by_contra missing
        have late := (Scan.lastAdd_lt (left.pos e mem)).mpr (joins need e mem up missing)
        exact late.not_ge (le.trans_eq eq)
      · exact log.prefix right (held j path seen rot) rot (left.pos _ mem) up (le.trans_eq eq)
    · rw [boundary, Finset.not_nonempty_iff_eq_empty.mp used, Finset.sup_empty] at le
      exact ((left.pos e mem).not_ge le).elim

theorem EntryLog.boundary_le (log : EntryLog g qs)
    (point : Checkpoint qs (i.val+1)) (leak : Query.compromise x s ∈ qs)
    (joins : NeedsInitial g qs i x → JoinsBefore g qs (i.val+1) s x) :
    rank qs s x (boundary g qs i x s) ≤ counter qs (g.atEvent (i.val+1)) x :=
  (log.boundary_le_iff (log.toActual.snapshot leak)
    (log.toActual.event point.2.1 point.2.2)).mpr
      ⟨joins, fun _ path _ _ ↦ Depends.in_view path⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
