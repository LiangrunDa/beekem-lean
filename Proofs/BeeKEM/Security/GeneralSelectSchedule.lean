module

public import Proofs.BeeKEM.Security.GeneralSelectPropagation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k : Nat} {g : DAG} {qs : List (Query (User m))}
  {i j : Slot q} {b : User m} {s : View}

def JoinedFirst (qs : List (Query (User m))) (b : User m) : Prop :=
  ∀ a e l, 0 < e → 0 < l → Query.add a b e ∈ qs → Query.update b l ∈ qs → e < l

def Once (qs : List (Query (User m))) (b : User m) : Prop :=
  (Query.create b 0 ∈ qs → ∀ a e, 0 < e → Query.add a b e ∉ qs) ∧
  (∀ a a' e e', 0 < e → 0 < e' → Query.add a b e ∈ qs → Query.add a' b e' ∈ qs → e = e')

theorem Once.joined_first (once : Once qs b) (log : EntryLog g qs) : JoinedFirst qs b := by
  intro a e l pos pl add up
  rcases log.entered l pl b up with creator | ⟨j, mem, u, joined⟩
  · exact (once.1 creator a e pos add).elim
  · have eq := once.2 a u e j pos (log.past l pl ⟨b, up⟩ j mem) add joined
    exact eq.trans_lt (g.ranked mem)

theorem JoinedFirst.in_order (joined : JoinedFirst qs b) (positive : ∀ l ∈ s, 0 < l) :
    InOrder qs s b :=
  fun l seen up j mem a add ↦ joined a j l (positive _ mem) (positive _ seen) add up

theorem JoinedFirst.initial (joined : JoinedFirst qs b) (log : Actual g qs)
    (leak : Query.compromise b s ∈ qs) (need : NeedsInitial g qs i b)
    (seen : ∃ e ∈ s, IsUpdate qs e) : InitialOrder g qs i b s := by
  obtain ⟨j, path, used⟩ := need
  refine ⟨seen, joined.in_order (log.positive b s leak), j, path, used, ?_⟩
  obtain ⟨a, sent, _⟩ := used
  exact joined.in_order (log.past _ (Nat.succ_pos _) ⟨a, sent⟩)

def Schedule (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (NeedsInitial g qs i x → JoinedFirst qs x ∧ ∃ e ∈ s, IsUpdate qs e) ∧
    (Early g qs (i.val+1) s → Forwarded g qs i x s)

theorem Schedule.propagated (h : Schedule g qs i) (log : Actual g qs) : Propagated g qs k i := by
  intro x s leak _
  obtain ⟨initial, sent⟩ := h x s leak
  exact ⟨fun need ↦ .inr ((initial need).1.initial log leak need (initial need).2), sent⟩

theorem Schedule.of_asked
    (spoken : ∀ j, Depends g qs i j → Asked qs (j.val+1))
    (initial : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x →
      JoinedFirst qs x ∧ ∃ e ∈ s, IsUpdate qs e) : Schedule g qs i :=
  fun x s leak ↦ ⟨initial x s leak, fun _ _ j path unasked ↦ (unasked (spoken j path)).elim⟩

theorem Schedule.of_once (log : EntryLog g qs)
    (initial : ∀ x s, Query.compromise x s ∈ qs → NeedsInitial g qs i x →
      Once qs x ∧ ∃ e ∈ s, IsUpdate qs e)
    (push : ∀ x s, Query.compromise x s ∈ qs →
      Early g qs (i.val+1) s → Forwarded g qs i x s) : Schedule g qs i :=
  fun x s leak ↦ ⟨fun need ↦
    ⟨(initial x s leak need).1.joined_first log, (initial x s leak need).2⟩, push x s leak⟩

theorem Schedule.timed (h : Schedule g qs i) (log : EntryLog g qs)
    (safe : BeePred g k qs) (asked : Asked qs (i.val+1)) :
    (least g qs i).Timed g qs k (i.val+1) :=
  (h.propagated log.toActual).timed log safe asked

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
