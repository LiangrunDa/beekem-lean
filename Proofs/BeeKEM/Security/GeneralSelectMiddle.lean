module

public import Proofs.BeeKEM.Security.GeneralSelectCounterCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k c n : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s t : View} {i j : Slot q}

theorem counter_mono (sub : s ⊆ t) : counter qs s x ≤ counter qs t x := by
  rw [counter_eq, counter_eq]
  exact Finset.card_le_card fun l mem ↦ (mem_rotations.mp mem).elim fun hl up ↦
    mem_rotations.mpr ⟨sub hl, up⟩

theorem counter_depends (path : Depends g qs i j) :
    counter qs (g.atEvent (j.val+1)) x ≤ counter qs (g.atEvent (i.val+1)) x :=
  counter_mono (g.event_subset (g.event_closed _) (Depends.in_view path))

theorem counter_seen (pos : 0 < counter qs s x) : ∃ e ∈ s, IsUpdate qs e := by
  obtain ⟨e, mem, up⟩ := counter_pos.mp pos
  exact ⟨e, mem, x, up⟩

def Middle (g : DAG) (qs : List (Query (User m))) (c : Nat) (x : User m) (s : View) : Prop :=
  0 < counter qs s x ∧ counter qs s x < counter qs (g.atEvent c) x

theorem Middle.early (mid : Middle g qs c x s) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs c)
    (leak : Query.compromise x s ∈ qs) (pos : 0 < k) : Early g qs c s := by
  by_contra late
  have witness : Witness g qs c x s := witness_of_not_early point.1 late
  have view := log.toActual.snapshot leak
  have event := log.toActual.event point.2.1 point.2.2
  have sub := (log.prefix_iff view event).mpr mid.2.le
  have nonempty := pos.trans_le (witness.difference safe leak view.closed)
  obtain ⟨e, mem⟩ := Finset.card_pos.mp nonempty
  exact (Finset.mem_sdiff.mp mem).2 (sub (Finset.mem_sdiff.mp mem).1)

theorem Middle.new_rotation (mid : Middle g qs c x s) :
    NewRotation qs (g.atEvent c) x s := by
  have lt := mid.2
  rw [counter_eq, counter_eq] at lt
  obtain ⟨e, mem, out⟩ := Finset.not_subset.mp
    (show ¬ Security.rotations qs (g.atEvent c) x ⊆ Security.rotations qs s x
      from fun sub ↦ lt.not_ge (Finset.card_le_card sub))
  obtain ⟨old, up⟩ := mem_rotations.mp mem
  exact ⟨e, old, up, fun he ↦ out (mem_rotations.mpr ⟨he, up⟩)⟩

def MiddleCheck (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k →
    (NeedsInitial g qs i x → LeafOK g qs k x s ∨ (InOrder qs s x ∧ Interval g qs k 0 x s)) ∧
    (Middle g qs (i.val+1) x s →
      ∀ j, Depends g qs i j → ¬ Asked qs (j.val+1) →
        ∀ a, Query.update a (j.val+1) ∈ qs → x ≠ a →
          0 < counter qs (g.atEvent (j.val+1)) x →
          counter qs (g.atEvent (j.val+1)) x ≤ counter qs s x →
          Interval g qs k (counter qs (g.atEvent (j.val+1)) x) x s)

theorem MiddleCheck.counterCheck (h : MiddleCheck g qs k i) (point : Checkpoint qs (i.val+1)) :
    CounterCheck g qs k i := by
  intro x s leak
  by_cases pos : 0 < k
  · obtain ⟨init, rows⟩ := h x s leak pos
    refine ⟨init, ?_⟩
    intro j path a sent ne count
    rcases lt_or_ge (counter qs s x) (counter qs (g.atEvent (j.val+1)) x) with unseen | le
    · exact .inl (.inl unseen)
    have nonempty := count.trans_le le
    by_cases charged : Asked qs (j.val+1)
    · exact .inr ⟨counter_seen nonempty, j.val+1,
        ⟨charged, Nat.succ_pos _, a, sent⟩, le_rfl, le⟩
    rcases lt_or_ge (counter qs s x) (counter qs (g.atEvent (i.val+1)) x) with mid | enough
    · exact rows ⟨nonempty, mid⟩ j path charged a sent ne count le
    · exact .inr ⟨counter_seen nonempty, _, point, counter_depends path, enough⟩
  · obtain rfl := Nat.eq_zero_of_not_pos pos
    exact ⟨fun _ ↦ .inl (.inr (Nat.zero_le _)), fun _ _ _ _ _ _ ↦ .inl (lt_or_ge _ _)⟩

theorem CounterCheck.middleCheck (h : CounterCheck g qs k i) : MiddleCheck g qs k i := by
  intro x s leak _
  obtain ⟨init, rows⟩ := h x s leak
  exact ⟨init, fun _ j path _ a sent ne count _ ↦ rows j path a sent ne count⟩

theorem middleCheck_iff_timed (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) :
    MiddleCheck g qs k i ↔ (least g qs i).Timed g qs k (i.val+1) := by
  rw [← counterCheck_iff_timed log safe point]
  exact ⟨fun ok ↦ ok.counterCheck point, CounterCheck.middleCheck⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
