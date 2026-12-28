module

public import Proofs.BeeKEM.Security.GeneralSelectCounted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k d : Nat} {g : DAG} {qs : List (Query (User m))}
  {i j l : Slot q} {b : User m} {s : View}

def LeafOK (g : DAG) (qs : List (Query (User m))) (k : Nat) (b : User m) (s : View) : Prop :=
  (∃ d, Witness g qs d b s ∧ JoinsBefore g qs d s b) ∨
    k ≤ ((Security.rotations qs s b).filter (Scan.lastAdd qs s b < ·)).card

def RowOK (g : DAG) (qs : List (Query (User m))) (k : Nat) (b : User m) (s : View)
    (l : Slot q) : Prop :=
  (∃ d, Witness g qs d b s ∧ l.val+1 ∈ g.atEvent d) ∨
    k ≤ ((Security.rotations qs s b).filter (l.val+1 < ·)).card

def Direct (g : DAG) (qs : List (Query (User m))) (k : Nat) (j : Slot q)
    (b : User m) (s : View) : Prop :=
  (RequiresInitial g qs j b → LeafOK g qs k b s) ∧
  (¬ Asked qs (j.val+1) → ∀ l, RequiresRow g qs j l → l.val+1 ∈ s →
    Query.update b (l.val+1) ∈ qs → RowOK g qs k b s l)

def Covered (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → 0 < k → ∀ j, Depends g qs i j → Direct g qs k j x s

theorem Direct.asked (log : Actual g qs) (ask : Asked qs (j.val+1))
    (seen : ∃ e ∈ s, IsUpdate qs e) (ordered : InOrder qs (g.past (j.val+1)) b)
    (joins : JoinsBefore g qs (j.val+1) s b) : Direct g qs k j b s :=
  ⟨fun need ↦ .inl ⟨_, Witness.of_initial log ask need ordered seen, joins⟩,
    fun no ↦ (no ask).elim⟩

theorem Direct.of_witness (w : Witness g qs d b s) (before : j.val+1 ∈ g.atEvent d)
    (joins : RequiresInitial g qs j b → JoinsBefore g qs d s b) : Direct g qs k j b s :=
  ⟨fun need ↦ .inl ⟨d, w, joins need⟩, fun _ _ edge _ _ ↦ .inl ⟨d, w,
    Finset.mem_insert_of_mem (before_of_before_at edge.before before)⟩⟩

theorem Direct.row_owner (log : Actual g qs) (edge : RequiresRow g qs j l)
    (up : Query.update b (l.val+1) ∈ qs) : ∃ a, Query.update a (j.val+1) ∈ qs ∧ b ≠ a := by
  obtain ⟨a, x, sent, ne, _, rot, _⟩ := edge
  obtain rfl := log.unique _ (Nat.succ_pos _) _ _ up rot
  exact ⟨a, sent, ne⟩

theorem Direct.of_sender (log : Actual g qs)
    (self : ∀ a, Query.update a (j.val+1) ∈ qs → b = a) : Direct g qs k j b s := by
  constructor
  · rintro ⟨a, sent, ne, _⟩
    exact (ne (self a sent)).elim
  · intro _ l edge _ up
    obtain ⟨a, sent, ne⟩ := row_owner log edge up
    exact (ne (self a sent)).elim

theorem Covered.counted (covered : Covered g qs k i) (log : Actual g qs)
    (safe : BeePred g k qs) (asked : Asked qs (i.val+1)) : Counted g qs k i := by
  intro x s leak
  by_cases pos : 0 < k
  · have all := covered x s leak pos
    constructor
    · rintro ⟨j, path, need⟩
      rcases (all j path).1 need with ⟨d, w, joins⟩ | many
      · exact w.leaf_count log safe leak joins
      · exact many
    · intro l path seen up
      rcases path.cases_tail with eq | ⟨j, prev, edge⟩
      · subst l
        have last := Archive.LastRotation.self g qs (i.val+1) x
        exact (Witness.of_latest asked seen up last).row_count log safe leak seen up last.1
      by_cases used : Asked qs (j.val+1)
      · exact (Witness.of_row log used edge seen up).row_count log safe leak seen up
          (Finset.mem_insert_of_mem edge.before)
      · rcases (all j prev).2 used l edge seen up with ⟨d, w, old⟩ | many
        · exact w.row_count log safe leak seen up old
        · exact many
  · have zero := Nat.eq_zero_of_not_pos pos
    exact ⟨fun _ ↦ zero.le.trans (Nat.zero_le _), fun _ _ _ _ ↦ zero.le.trans (Nat.zero_le _)⟩

theorem Covered.timed (covered : Covered g qs k i) (log : Actual g qs)
    (safe : BeePred g k qs) (asked : Asked qs (i.val+1)) :
    (least g qs i).Timed g qs k (i.val+1) := (covered.counted log safe asked).timed _

theorem Counted.covered (ok : Counted g qs k i) : Covered g qs k i := by
  intro x s leak _ j path
  exact ⟨fun need ↦ .inr ((ok x s leak).1 ⟨j, path, need⟩),
    fun _ l edge seen up ↦ .inr ((ok x s leak).2 l (path.tail edge) seen up)⟩

theorem covered_iff_timed (log : Actual g qs) (safe : BeePred g k qs)
    (asked : Asked qs (i.val+1)) (update : IsUpdate qs (i.val+1)) :
    Covered g qs k i ↔ (least g qs i).Timed g qs k (i.val+1) :=
  ⟨fun h ↦ h.timed log safe asked, fun h ↦ (log.counted safe asked update h).covered⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
