module

public import Proofs.BeeKEM.Security.GeneralSelectMiddle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k : Nat} {g : DAG} {qs : List (Query (User m))} {i : Slot q}

def Endpoints (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → ¬ Middle g qs (i.val+1) x s

def InitialSeen (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x →
    ∃ e ∈ s, Query.update x e ∈ qs

def OrderedJoins (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x → JoinsBefore g qs (i.val+1) s x

theorem Counted.initial_seen (counts : Counted g qs k i) (pos : 0 < k) : InitialSeen g qs i := by
  intro x s leak need
  have many := (counts x s leak).1 need
  obtain ⟨e, mem⟩ := Finset.card_pos.mp (pos.trans_le many)
  exact ⟨e, mem_rotations.mp (Finset.mem_filter.mp mem).1⟩

theorem Endpoints.of_single
    (one : ∀ x s, Query.compromise x s ∈ qs → counter qs (g.atEvent (i.val+1)) x ≤ 1) :
    Endpoints g qs i := by
  rintro x s leak ⟨pos, lt⟩
  have := one x s leak
  omega

theorem Endpoints.of_received
    (received : ∀ x s, Query.compromise x s ∈ qs →
      ∀ e ∈ g.atEvent (i.val+1), Query.update x e ∈ qs → e ∈ s) : Endpoints g qs i := by
  rintro x s leak mid
  obtain ⟨e, old, up, absent⟩ := mid.new_rotation
  exact absent (received x s leak e old up)

theorem OrderedJoins.of_once (log : EntryLog g qs)
    (once : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x → Once qs x) :
    OrderedJoins g qs i :=
  fun x s leak need ↦ (((once x s leak need).joined_first log).in_order
    (log.positive x s leak)).before _ _

theorem OrderedJoins.of_joined (log : Actual g qs)
    (before : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x → JoinedFirst qs x) :
    OrderedJoins g qs i :=
  fun x s leak need ↦ ((before x s leak need).in_order (log.positive x s leak)).before _ _

theorem Endpoints.middleCheck (ends : Endpoints g qs i) (log : EntryLog g qs)
    (point : Checkpoint qs (i.val+1)) (order : OrderedJoins g qs i)
    (seen : InitialSeen g qs i) : MiddleCheck g qs k i := by
  intro x s leak _
  refine ⟨?_, fun mid ↦ (ends x s leak mid).elim⟩
  intro need
  have count := counter_pos.mpr (seen x s leak need)
  have le : counter qs (g.atEvent (i.val+1)) x ≤ counter qs s x :=
    le_of_not_gt fun lt ↦ ends x s leak ⟨count, lt⟩
  exact .inl (.inl ⟨_, Witness.of_counter log point leak (counter_seen count) le,
    order x s leak need⟩)

theorem Endpoints.timed (ends : Endpoints g qs i) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (order : OrderedJoins g qs i) (seen : InitialSeen g qs i) :
    (least g qs i).Timed g qs k (i.val+1) :=
  (middleCheck_iff_timed log safe point).mp (ends.middleCheck log point order seen)

theorem Endpoints.timed_iff (ends : Endpoints g qs i) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (order : OrderedJoins g qs i) (pos : 0 < k) :
    (least g qs i).Timed g qs k (i.val+1) ↔ InitialSeen g qs i :=
  ⟨fun h ↦ (log.toActual.counted safe point.1 point.2.2 h).initial_seen pos,
    ends.timed log safe point order⟩

theorem timed_of_single (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (one : ∀ x s, Query.compromise x s ∈ qs → counter qs (g.atEvent (i.val+1)) x ≤ 1)
    (once : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x → Once qs x)
    (seen : InitialSeen g qs i) : (least g qs i).Timed g qs k (i.val+1) :=
  (Endpoints.of_single one).timed log safe point (.of_once log once) seen

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
