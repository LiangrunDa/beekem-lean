module

public import Proofs.BeeKEM.Security.PhaseTrafficEdge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

def NewJoins (g : DAG) (qs : List (Query (User m))) (d : Nat) (x : User m) (s : View) : Prop :=
  ∀ e ∈ g.atEvent d, Query.update x e ∈ qs → e ∉ s →
    ∀ l ∈ g.atEvent d, ∀ a, Query.add a x l ∈ qs → l < e

def Participant (g : DAG) (qs : List (Query (User m))) (d : Nat) (x : User m) : Prop :=
  ∃ p ∈ g.atEvent d, ∃ a, Query.update a p ∈ qs ∧ x ≠ a ∧ Entered qs (g.past p) x

def Admission (g : DAG) (qs : List (Query (User m))) (d : Nat) (x : User m) (s : View) : Prop :=
  ((∃ o ∈ s, IsUpdate qs o) ∧
   ((InOrder qs s x ∧ NewJoins g qs d x s) ∨
     ∃ c, Checkpoint qs c ∧ Received g qs x s c ∧ JoinsBefore g qs c s x)) ∨
  Through qs s (Scan.lastAdd qs s x)

def Rule (g : DAG) (qs : List (Query (User m))) (d : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (Participant g qs d x → Admission g qs d x s) ∧ Boundary g qs d x s

theorem Admission.of_joined (point : Checkpoint qs d) (log : Actual g qs)
    (leak : Query.compromise x s ∈ qs) (joined : JoinedFirst qs x)
    (seen : ∃ o ∈ s, IsUpdate qs o) : Admission g qs d x s := by
  refine .inl ⟨seen, .inl ⟨joined.in_order (log.positive x s leak), ?_⟩⟩
  have domain := log.event point.2.1 point.2.2
  exact fun _ mem up _ ↦ joined.in_order domain.pos _ mem up

theorem Admission.of_received (point : Checkpoint qs d) (before : Received g qs x s d)
    (seen : ∃ o ∈ s, IsUpdate qs o) (joined : JoinsBefore g qs d s x) :
    Admission g qs d x s :=
  .inl ⟨seen, .inr ⟨d, point, before, joined⟩⟩

theorem participant (path : Depends g qs i j) (h : RequiresInitial g qs j x) :
    Participant g qs (i.val+1) x := by
  obtain ⟨a, sent, other, entered, _⟩ := h
  exact ⟨_, path.in_view, a, sent, other, entered⟩

theorem NewJoins.before (order : NewJoins g qs (i.val+1) x s)
    (log : Actual g qs) (path : Depends g qs i j) (h : RequiresInitial g qs j x) :
    Received g qs x s (j.val+1) := by
  obtain ⟨u, sent, ne, _, initial⟩ := h
  intro l mem rot
  have prior := (Finset.mem_insert.mp mem).resolve_left fun eq ↦
    ne (log.unique _ (Nat.succ_pos _) x u (by rw [eq] at rot; exact rot) sent)
  by_contra after
  have sub := g.event_subset (g.event_closed _) path.in_view
  apply initial
  refine ⟨l, prior, log.past _ (Nat.succ_pos _) ⟨u, sent⟩ l prior, rot, ?_⟩
  exact fun _ le ↦ order l (sub mem) rot after _ (sub (Finset.mem_insert_of_mem le))

theorem Admission.initial (admit : Admission g qs (i.val+1) x s)
    (bound : Boundary g qs (i.val+1) x s) (log : EntryLog g qs) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) (point : Checkpoint qs (i.val+1))
    (path : Depends g qs i j) (used : RequiresInitial g qs j x) :
    k ≤ Scan.later qs s x (Scan.lastAdd qs s x) := by
  rcases admit with ⟨seen, ⟨joins, future⟩ | ⟨c, cp, before, order⟩⟩ | ⟨c, cp, mem, le⟩
  · have earlier := future.before log.toActual path used
    obtain ⟨c, cp, before, _⟩ := bound.stamp log leak point path earlier
    exact covered_leaf log safe leak seen cp (joins.before _ _) (no_restore before)
  · exact covered_leaf log safe leak seen cp order (no_restore before)
  · rw [← Scan.after_adds]
    have closed := log.closed x s leak
    exact (Suffix.of_number cp mem closed le).bound safe leak closed

theorem Boundary.row (bound : Boundary g qs (i.val+1) x s) (log : EntryLog g qs)
    (safe : BeePred g k qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs (i.val+1)) (path : Depends g qs i j)
    (seen : j.val+1 ∈ s) (up : Query.update x (j.val+1) ∈ qs) :
    k ≤ Scan.issuedAfter qs s x (j.val+1) := by
  have old : Received g qs x s (j.val+1) :=
    fun _ mem _ ↦ g.event_subset (log.closed _ _ leak) seen mem
  obtain ⟨_, cp, before, mem⟩ := bound.stamp log leak point path old
  exact covered_row log safe leak seen up cp mem (no_restore before)

theorem Rule.wallet (rule : Rule g qs (i.val+1)) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1)) :
    (rosterLeast g qs i).OutsideWallet qs k := by
  intro u v leak
  obtain ⟨admission, bound⟩ := rule _ _ leak
  constructor
  · intro mark
    obtain ⟨j, path, used⟩ := (rosterLeast_initial.mp mark).needs
    exact (admission (participant path used)).initial bound log safe leak point path used
  · intro j mark
    exact bound.row log safe leak point (rosterLeast_row.mp mark).depends

theorem Rule.duties (rule : Rule g qs (i.val+1)) (log : RealLog g qs)
    (safe : BeePred g k qs) (pos : 0 < k) (point : Checkpoint qs (i.val+1)) :
    Duties g qs k i :=
  duties_of_wallet log pos (rule.wallet log.toEntryLog safe point)

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
