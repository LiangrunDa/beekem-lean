module

public import Proofs.BeeKEM.Security.GeneralSelectPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k d : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

def Between (g : DAG) (qs : List (Query (User m))) (i : Slot q)
    (x : User m) (s : View) (d : Nat) : Prop :=
  Checkpoint qs d ∧
    rank qs s x (boundary g qs i x s) ≤ counter qs (g.atEvent d) x ∧
    counter qs (g.atEvent d) x ≤ counter qs s x

def Spanned (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → (boundaries g qs i x s).Nonempty →
    (∃ e ∈ s, IsUpdate qs e) ∧ ∃ d, Between g qs i x s d

def BySnapshot (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → (boundaries g qs i x s).Nonempty →
    Interval g qs k (rank qs s x (boundary g qs i x s)) x s

theorem Spanned.bySnapshot (covered : Spanned g qs i) : BySnapshot g qs k i :=
  fun x s leak used ↦ .inr (covered x s leak used)

theorem BySnapshot.cleared (covered : BySnapshot g qs k i)
    (log : EntryLog g qs) (safe : BeePred g k qs) : Cleared g qs k i := by
  intro x s leak used
  have gap := (covered x s leak used).gap log safe leak
  exact gap.resolve_left (Nat.sub_le _ _).not_gt

theorem Cleared.bySnapshot (h : Cleared g qs k i) : BySnapshot g qs k i :=
  fun x s leak used ↦ .inl (.inr (h x s leak used))

theorem bySnapshot_iff_timed (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) :
    BySnapshot g qs k i ↔ (least g qs i).Timed g qs k (i.val+1) := by
  rw [← cleared_iff_timed log.toActual safe point]
  exact ⟨fun h ↦ h.cleared log safe, Cleared.bySnapshot⟩

theorem Spanned.timed (h : Spanned g qs i) (log : EntryLog g qs)
    (safe : BeePred g k qs) : (least g qs i).Timed g qs k (i.val+1) :=
  (h.bySnapshot.cleared log safe).counted.timed _

def Received (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (d : Nat) : Prop :=
  ∀ l ∈ g.atEvent d, Query.update x l ∈ qs → l ∈ s

theorem between_iff (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs) :
    Between g qs i x s d ↔ Checkpoint qs d ∧ Received g qs x s d ∧
      (NeedsInitial g qs i x → JoinsBefore g qs d s x) ∧
      ∀ j, Depends g qs i j → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
        j.val+1 ∈ g.atEvent d := by
  unfold Between
  apply and_congr_right
  intro point
  have view := log.toActual.snapshot leak
  have event := log.toActual.event point.2.1 point.2.2
  rw [log.counter_le_iff event view, log.boundary_le_iff view event, and_comm]
  rfl

def PerInput (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (NeedsInitial g qs i x →
      (∃ e ∈ s, IsUpdate qs e) ∧
      ∃ d, Checkpoint qs d ∧ Received g qs x s d ∧ JoinsBefore g qs d s x) ∧
    ∀ j, Depends g qs i j → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs →
      ∃ d, Checkpoint qs d ∧ Received g qs x s d ∧ j.val+1 ∈ g.atEvent d

theorem PerInput.spanned (h : PerInput g qs i) (log : EntryLog g qs) : Spanned g qs i := by
  intro x s leak used
  obtain ⟨initial, rows⟩ := h x s leak
  have view := log.toActual.snapshot leak
  rcases mem_boundaries.mp (boundary_mem used) with ⟨need, eq⟩ | ⟨j, path, seen, up, eq⟩
  · obtain ⟨event, d, point, received, joins⟩ := initial need
    have support := log.toActual.event point.2.1 point.2.2
    refine ⟨event, d, point, (log.rank_le_iff view support).mpr ?_,
      (log.counter_le_iff support view).mpr received⟩
    intro e he rot le
    by_contra absent
    have late := (Scan.lastAdd_lt (view.pos _ he)).mpr (joins e he rot absent)
    exact late.not_ge (le.trans_eq eq)
  · obtain ⟨d, point, received, first⟩ := rows j path seen up
    have support := log.toActual.event point.2.1 point.2.2
    refine ⟨⟨_, seen, x, up⟩, d, point, (log.rank_le_iff view support).mpr ?_,
      (log.counter_le_iff support view).mpr received⟩
    exact fun e he rot le ↦ log.prefix support first up (view.pos e he) rot (le.trans_eq eq)

theorem Spanned.perInput (h : Spanned g qs i) (log : EntryLog g qs) : PerInput g qs i := by
  intro x s leak
  constructor
  · intro need
    obtain ⟨event, d, covered⟩ := h x s leak
      ⟨_, mem_boundaries.mpr (.inl ⟨need, rfl⟩)⟩
    obtain ⟨point, received, joins, _⟩ := (between_iff log leak).mp covered
    exact ⟨event, d, point, received, joins need⟩
  · intro j path seen up
    obtain ⟨_, d, covered⟩ := h x s leak
      ⟨_, mem_boundaries.mpr (.inr ⟨j, path, seen, up, rfl⟩)⟩
    obtain ⟨point, received, _, rows⟩ := (between_iff log leak).mp covered
    exact ⟨d, point, received, rows j path seen up⟩

theorem spanned_iff_perInput (log : EntryLog g qs) : Spanned g qs i ↔ PerInput g qs i :=
  ⟨fun h ↦ h.perInput log, fun h ↦ h.spanned log⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
