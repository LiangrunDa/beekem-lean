module

public import Proofs.BeeKEM.Security.GeneralSelectRecovery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k : Nat} {g : DAG} {qs : List (Query (User m))}
  {i j : Slot q} {b : User m} {s : View}

def Forwarded (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) (s : View) :
    Prop :=
  NewRotation qs (g.atEvent (i.val+1)) b s →
    ∀ j, Depends g qs i j → ¬ Asked qs (j.val+1) → Entered qs (g.past (j.val+1)) b →
      (∃ a, Query.update a (j.val+1) ∈ qs ∧ b ≠ a) →
      NewRotation qs (g.past (j.val+1)) b s

def InitialOrder (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) (s : View) :
    Prop :=
  (∃ e ∈ s, IsUpdate qs e) ∧ InOrder qs s b ∧
    ∃ j, Depends g qs i j ∧ RequiresInitial g qs j b ∧ InOrder qs (g.past (j.val+1)) b

def Propagated (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k →
    (NeedsInitial g qs i x → LeafOK g qs k x s ∨ InitialOrder g qs i x s) ∧
    (Early g qs (i.val+1) s → Forwarded g qs i x s)

theorem InitialOrder.leaf (order : InitialOrder g qs i b s)
    (forward : Early g qs (i.val+1) s → Forwarded g qs i b s)
    (log : Actual g qs) (safe : BeePred g k qs) (asked : Asked qs (i.val+1))
    (leak : Query.compromise b s ∈ qs) : LeafOK g qs k b s := by
  obtain ⟨seen, joins, j, path, need, before⟩ := order
  by_cases early : Early g qs (i.val+1) s
  · by_cases used : Asked qs (j.val+1)
    · exact .inl ⟨_, Witness.of_initial log used need before seen, joins.before g _⟩
    · have new := early.recovery safe asked leak seen
      have absent := log.absent need before
      obtain ⟨a, sent, ne, entered, _⟩ := need
      obtain ⟨e, mem, up, _⟩ := forward early new j path used entered ⟨a, sent, ne⟩
      exact (absent e (Finset.mem_insert_of_mem mem) up).elim
  · exact .inl ⟨_, witness_of_not_early asked early, joins.before g _⟩

theorem Propagated.covered (policy : Propagated g qs k i)
    (log : EntryLog g qs) (safe : BeePred g k qs) (asked : Asked qs (i.val+1)) :
    Covered g qs k i := by
  intro x s leak pos j path
  obtain ⟨initial, forward⟩ := policy x s leak pos
  constructor
  · intro need
    exact (initial ⟨j, path, need⟩).elim id fun order ↦
      order.leaf forward log.toActual safe asked leak
  · intro unasked l edge seen up
    by_cases early : Early g qs (i.val+1) s
    · have new := early.recovery safe asked leak ⟨l.val+1, seen, x, up⟩
      have sent := Direct.row_owner log.toActual edge up
      have next := forward early new j path unasked (log.input_entered edge up) sent
      exact (log.recovered leak next edge up seen).elim
    · exact .inl ⟨_, witness_of_not_early asked early, Depends.in_view (path.tail edge)⟩

theorem Propagated.timed (policy : Propagated g qs k i)
    (log : EntryLog g qs) (safe : BeePred g k qs) (asked : Asked qs (i.val+1)) :
    (least g qs i).Timed g qs k (i.val+1) :=
  (policy.covered log safe asked).timed log.toActual safe asked

theorem Propagated.of_advanced
    (asked : Asked qs (i.val+1))
    (late : ∀ x s, Query.compromise x s ∈ qs → Archive.Advanced g qs k (i.val+1) s)
    (joins : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x →
      JoinsBefore g qs (i.val+1) s x) : Propagated g qs k i := by
  intro x s leak pos
  have advanced := late x s leak
  constructor
  · intro need
    exact .inl (.inl ⟨_, Witness.of_advanced asked advanced pos, joins x s leak need⟩)
  · intro early
    obtain ⟨j, seen, up, after⟩ := advanced pos
    exact (after (early j seen up)).elim

theorem Propagated.of_asked
    (all : ∀ j, Depends g qs i j → Asked qs (j.val+1))
    (order : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x →
      InitialOrder g qs i x s) : Propagated g qs k i := by
  intro x s leak _
  exact ⟨fun need ↦ .inr (order x s leak need),
    fun _ _ j path never ↦ (never (all j path)).elim⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
