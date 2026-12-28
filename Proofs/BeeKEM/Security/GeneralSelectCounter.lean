module

public import Proofs.BeeKEM.Security.GeneralSelectSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m e d : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s t : View}

structure Positive (g : DAG) (s : View) : Prop where
  closed : g.Closed s
  pos : ∀ i ∈ s, 0 < i

theorem Actual.event (log : Actual g qs) (pos : 0 < d) (up : IsUpdate qs d) :
    Positive g (g.atEvent d) := by
  refine ⟨g.event_closed d, ?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | old
  · exact pos
  · exact log.past _ pos up i old

theorem Actual.snapshot (log : Actual g qs) (leak : Query.compromise x s ∈ qs) :
    Positive g s := ⟨log.closed x s leak, log.positive x s leak⟩

def counter (qs : List (Query (User m))) (s : View) (x : User m) : Nat :=
  (s.filter fun j ↦ (x,j) ∈ Scan.updates qs).card

theorem counter_eq : counter qs s x = (Security.rotations qs s x).card := by
  unfold counter
  congr 1
  ext i
  simp only [Finset.mem_filter, Scan.mem_updates, mem_rotations]

theorem counter_pos : 0 < counter qs s x ↔ ∃ e ∈ s, Query.update x e ∈ qs := by
  rw [counter_eq, Finset.card_pos]
  simp only [Finset.Nonempty, mem_rotations]

theorem EntryLog.prefix (log : EntryLog g qs) (domain : Positive g s)
    (mem : e ∈ s) (up : Query.update x e ∈ qs) {j : Nat}
    (pos : 0 < j) (event : Query.update x j ∈ qs) (le : j ≤ e) : j ∈ s := by
  rcases le.eq_or_lt with eq | lt
  · exact eq.symm ▸ mem
  have before := (log.ordered x j e pos (domain.pos e mem) event up).resolve_right
    fun late ↦ lt.not_ge (Finset.mem_insert.mp late |>.elim Eq.le (fun h ↦ (g.ranked h).le))
  exact g.event_subset domain.closed mem before

theorem EntryLog.comparable (log : EntryLog g qs) (left : Positive g s)
    (right : Positive g t) (x : User m) :
    Security.rotations qs s x ⊆ Security.rotations qs t x ∨
      Security.rotations qs t x ⊆ Security.rotations qs s x := by
  by_cases sub : Security.rotations qs s x ⊆ Security.rotations qs t x
  · exact .inl sub
  right
  obtain ⟨i, old, absent⟩ := Finset.not_subset.mp sub
  obtain ⟨hi, up⟩ := mem_rotations.mp old
  intro j newer
  obtain ⟨hj, rot⟩ := mem_rotations.mp newer
  have before := (log.ordered x j i (right.pos j hj) (left.pos i hi) rot up).resolve_right
    fun late ↦ absent (mem_rotations.mpr ⟨g.event_subset right.closed hj late, up⟩)
  exact mem_rotations.mpr ⟨g.event_subset left.closed hi before, rot⟩

theorem EntryLog.prefix_iff (log : EntryLog g qs) (left : Positive g s) (right : Positive g t) :
    Security.rotations qs s x ⊆ Security.rotations qs t x ↔ counter qs s x ≤ counter qs t x := by
  rw [counter_eq, counter_eq]
  constructor
  · exact Finset.card_le_card
  · intro le
    rcases log.comparable left right x with sub | sub
    · exact sub
    · exact (Finset.eq_of_subset_of_card_le sub le).symm.subset

theorem EntryLog.latest_seen (log : EntryLog g qs) (domain : Positive g (g.atEvent d))
    (view : Positive g s) (last : Archive.LastRotation g qs d x e)
    (rot : Query.update x e ∈ qs) :
    e ∈ s ↔ counter qs (g.atEvent d) x ≤ counter qs s x := by
  rw [← log.prefix_iff domain view]
  constructor
  · intro seen j mem
    obtain ⟨old, up⟩ := mem_rotations.mp mem
    exact mem_rotations.mpr ⟨log.prefix view seen rot (domain.pos j old) up (last.2 j old up), up⟩
  · intro sub
    exact (mem_rotations.mp (sub (mem_rotations.mpr ⟨last.1, rot⟩))).1

theorem EntryLog.counter_split (log : EntryLog g qs) (domain : Positive g (g.atEvent d))
    (view : Positive g s) (last : Archive.LastRotation g qs d x e) (rot : Query.update x e ∈ qs)
    (seen : e ∈ s) :
    counter qs (g.atEvent d) x + ((Security.rotations qs s x).filter (e < ·)).card =
      counter qs s x := by
  have le := (log.latest_seen domain view last rot).mp seen
  have sub := (log.prefix_iff domain view).mpr le
  have eq : (Security.rotations qs s x).filter (e < ·) =
      Security.rotations qs s x \ Security.rotations qs (g.atEvent d) x := by
    ext j
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun mem ↦ ?_
    obtain ⟨hj, up⟩ := mem_rotations.mp mem
    constructor
    · exact fun late old ↦ late.not_ge (last.2 j (mem_rotations.mp old).1 up)
    · exact fun absent ↦ lt_of_not_ge fun prior ↦ absent (mem_rotations.mpr
        ⟨log.prefix domain last.1 rot (view.pos j hj) up prior, up⟩)
  rw [counter_eq, counter_eq, eq, Nat.add_comm, Finset.card_sdiff_add_card_eq_card sub]

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
