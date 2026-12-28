module

public import Proofs.BeeKEM.Security.GeneralRecoveryDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k e : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i j l : Slot q}

def InputAt (g : DAG) (qs : List (Query (User m))) (j : Slot q) (x : User m) (s : View) : Prop :=
  RosterInitial g qs j x ∨
    ∃ l, RosterRow g qs j l ∧ l.val+1 ∈ s ∧ Query.update x (l.val+1) ∈ qs

theorem InputAt.used (input : InputAt g qs j x s) (log : Actual g qs) : InUse g qs j x := by
  rcases input with initial | ⟨_, edge, _, up⟩
  · exact inUse_of_initial initial
  · exact inUse_of_row log edge up

theorem InputAt.entered (input : InputAt g qs j x s) (log : EntryLog g qs) :
    Entered qs (g.past (j.val+1)) x := by
  rcases input with ⟨⟨_, _, _, entered, _⟩, _⟩ | ⟨_, edge, _, up⟩
  · exact entered
  · exact log.input_entered edge.required up

def LocalOrder (g : DAG) (qs : List (Query (User m))) (i : Slot q) (x : User m) (s : View) :
    Prop :=
  (∃ o ∈ s, IsUpdate qs o) ∧ JoinsBefore g qs (i.val+1) s x ∧
    ∃ j, RosterDepends g qs i j ∧ RosterInitial g qs j x ∧
      (Asked qs (j.val+1) → JoinsBefore g qs (j.val+1) s x) ∧
      ∀ e ∈ g.past (j.val+1), Query.update x e ∈ qs → e ∉ s → BeforeRecovery g qs j x e

def PassedOn (g : DAG) (qs : List (Query (User m))) (i : Slot q) (x : User m) (s : View) :
    Prop :=
  ∀ j, RosterDepends g qs i j → ¬ Asked qs (j.val+1) → InputAt g qs j x s →
    NewRotation qs (g.past (j.val+1)) x s

def Selective (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (RosterNeeds g qs i x → LocalOrder g qs i x s) ∧
    (Restored g qs x s (i.val+1) → PassedOn g qs i x s)

theorem InUse.before (h : InUse g qs j x) (log : Actual g qs) (recovery : Recovery g qs x s e)
    (got : e ∈ g.atEvent (j.val+1)) : e ∈ g.past (j.val+1) := by
  obtain ⟨a, sent, ne⟩ := h.2
  apply (Finset.mem_insert.mp got).resolve_left
  intro eq
  subst e
  exact ne (log.unique _ (Nat.succ_pos _) x a recovery.2.1 sent)

theorem Restored.new (h : Restored g qs x s (j.val+1)) (log : Actual g qs)
    (used : InUse g qs j x) : NewRotation qs (g.past (j.val+1)) x s := by
  obtain ⟨a, found, mem⟩ := h
  have recov := firstRecovery_spec found
  exact ⟨a, used.before log recov mem, recov.2.1, recov.unseen⟩

theorem LocalOrder.settled (order : LocalOrder g qs i x s) (log : Actual g qs)
    (point : Checkpoint qs (i.val+1))
    (next : Restored g qs x s (i.val+1) → PassedOn g qs i x s) :
    ¬ PendingLeaf g qs x s := by
  intro pending
  obtain ⟨_, joins, b, path, need, timely, before⟩ := order
  have active := inUse_of_initial need
  obtain ⟨a, sent, _⟩ := active.2
  have new : NewRotation qs (g.past (b.val+1)) x s := by
    by_cases asked : Asked qs (b.val+1)
    · exact (pending (b.val+1) ⟨asked, Nat.succ_pos _, a, sent⟩ (timely asked)).new log active
    · exact next (pending _ point joins) b path asked (.inl need)
  obtain ⟨r, old, rot, unseen⟩ := new
  exact need.1.elim fun _ data ↦ data.2.2.2
    ⟨r, old, log.past _ (Nat.succ_pos _) ⟨a, sent⟩ _ old, rot, before r old rot unseen⟩

theorem Selective.review (h : Selective g qs i) (log : EntryLog g qs)
    (point : Checkpoint qs (i.val+1)) : Review g qs k i := by
  intro b v leak _
  obtain ⟨first, next⟩ := h b v leak
  refine ⟨fun need ↦ ⟨(first need).1, fun p ↦
    ((first need).settled log.toActual point next p).elim⟩, ?_⟩
  intro u found mem j path unasked _ l edge seen up _
  have new := next ⟨u, found, mem⟩ j path unasked (.inr ⟨l, edge, seen, up⟩)
  exact (log.recovered leak new edge.required up seen).elim

theorem Selective.clear (h : Selective g qs i) (log : EntryLog g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) : Scan.walletClear g qs k i = true :=
  (review_iff log safe point).mp (h.review log point)

theorem Selective.uniform (h : Selective g qs i) (log : EntryLog g qs)
    (point : Checkpoint qs (i.val+1)) : Scan.uniformClear g qs i = true :=
  Scan.uniformClear_iff.mpr fun _ safe ↦ h.clear log safe point

theorem JoinedFirst.localOrder (h : JoinedFirst qs x) (log : Actual g qs)
    (leak : Query.compromise x s ∈ qs) (need : RosterNeeds g qs i x)
    (seen : ∃ o ∈ s, IsUpdate qs o) : LocalOrder g qs i x s := by
  obtain ⟨j, path, initial⟩ := need
  have order := h.in_order (log.positive _ _ leak)
  refine ⟨seen, order.before _ _, j, path, initial, fun _ ↦ order.before _ _, ?_⟩
  obtain ⟨a, sent, _⟩ := (inUse_of_initial initial).2
  exact fun _ mem up _ ↦ h.in_order (log.past _ (Nat.succ_pos _) ⟨a, sent⟩) _ mem up

theorem Schedule.selective (h : Schedule g qs i) (log : EntryLog g qs) :
    Selective g qs i := by
  intro b v leak
  obtain ⟨first, forward⟩ := h b v leak
  constructor
  · intro need
    obtain ⟨order, seen⟩ := first need.needs
    exact order.localOrder log.toActual leak need seen
  · intro restored j path unasked input
    have early := restored.early
    obtain ⟨e, found, mem⟩ := restored
    have recovery := firstRecovery_spec found
    exact forward early ⟨e, mem, recovery.2.1, recovery.unseen⟩ j path.depends unasked
      (input.entered log) (input.used log.toActual).2

theorem Selective.of_asked (all : ∀ j, RosterDepends g qs i j → Asked qs (j.val+1))
    (order : ∀ x s, Query.compromise x s ∈ qs → RosterNeeds g qs i x → LocalOrder g qs i x s) :
    Selective g qs i :=
  fun x s leak ↦ ⟨order x s leak, fun _ j path unasked ↦ (unasked (all j path)).elim⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
