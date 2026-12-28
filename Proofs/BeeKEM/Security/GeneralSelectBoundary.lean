module

public import Proofs.BeeKEM.Security.GeneralSelectEndpoints

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m q k r e : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i : Slot q}

def boundaries (g : DAG) (qs : List (Query (User m))) (i : Slot q)
    (x : User m) (s : View) : View :=
  let selected := least g qs i
  let rows := Finset.univ.filter fun j ↦ selected.row j = true ∧ j.val+1 ∈ s ∧
    (x,j.val+1) ∈ Scan.updates qs
  let ids := rows.image fun j ↦ j.val+1
  if selected.initial x then insert (Scan.lastAdd qs s x) ids else ids

theorem mem_boundaries : e ∈ boundaries g qs i x s ↔
    (NeedsInitial g qs i x ∧ e = Scan.lastAdd qs s x) ∨
      ∃ j, Depends g qs i j ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ qs ∧ e = j.val+1 := by
  simp only [boundaries, ← least_initial, ← least_row]
  split <;> rename_i marked <;>
    simp only [marked, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, Scan.mem_updates, true_and]
  all_goals
    simp only [and_assoc]
    grind

def boundary (g : DAG) (qs : List (Query (User m))) (i : Slot q)
    (x : User m) (s : View) : Nat := (boundaries g qs i x s).sup id

theorem boundary_mem (used : (boundaries g qs i x s).Nonempty) :
    boundary g qs i x s ∈ boundaries g qs i x s := by
  simpa [boundary] using (Finset.sup_mem_of_nonempty (f := id) used)

theorem le_boundary (mem : e ∈ boundaries g qs i x s) : e ≤ boundary g qs i x s :=
  Finset.le_sup (f := id) mem

def rank (qs : List (Query (User m))) (s : View) (x : User m) (r : Nat) : Nat :=
  counter qs s x - Scan.later qs s x r

theorem rank_add : rank qs s x r + Scan.later qs s x r = counter qs s x := by
  have le : Scan.later qs s x r ≤ counter qs s x := by
    rw [Scan.later_eq, counter_eq]
    exact Finset.card_filter_le _ _
  exact Nat.sub_add_cancel le

theorem rank_iff : rank qs s x r + k ≤ counter qs s x ↔
    k ≤ ((Security.rotations qs s x).filter (r < ·)).card := by
  rw [← Scan.later_eq]
  have eq := rank_add (qs := qs) (s := s) (x := x) (r := r)
  omega

def Cleared (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → (boundaries g qs i x s).Nonempty →
    rank qs s x (boundary g qs i x s) + k ≤ counter qs s x

theorem Counted.cleared (h : Counted g qs k i) : Cleared g qs k i := by
  intro x s leak used
  apply rank_iff.mpr
  rcases mem_boundaries.mp (boundary_mem used) with ⟨needed, eq⟩ | ⟨j, path, seen, up, eq⟩
  · rw [eq]
    exact (h x s leak).1 needed
  · rw [eq]
    exact (h x s leak).2 _ path seen up

theorem Cleared.counted (h : Cleared g qs k i) : Counted g qs k i := by
  intro x s leak
  have enough (e : Nat) (mem : e ∈ boundaries g qs i x s) :
      k ≤ ((Security.rotations qs s x).filter (e < ·)).card := by
    have many := rank_iff.mp (h x s leak ⟨e, mem⟩)
    apply many.trans
    apply Finset.card_le_card
    intro l hl
    obtain ⟨rot, late⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨rot, (le_boundary mem).trans_lt late⟩
  exact ⟨fun need ↦ enough _ (mem_boundaries.mpr (.inl ⟨need, rfl⟩)),
    fun j path seen up ↦ enough _ (mem_boundaries.mpr (.inr ⟨j, path, seen, up, rfl⟩))⟩

def clears (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Bool :=
  (Scan.leaks qs).all fun z ↦
    let cuts := boundaries g qs i z.1 z.2
    decide (cuts.Nonempty → k ≤ Scan.later qs z.2 z.1 (cuts.sup id))

theorem clears_iff : clears g qs k i = true ↔ Cleared g qs k i := by
  simp only [clears, List.all_eq_true, Prod.forall, Scan.mem_leaks, decide_eq_true_eq,
    Cleared, rank_iff, Scan.later_eq, boundary]

theorem cleared_iff_timed (log : Actual g qs) (safe : BeePred g k qs)
    (point : Checkpoint qs (i.val+1)) :
    Cleared g qs k i ↔ (least g qs i).Timed g qs k (i.val+1) := by
  rw [← counted_iff_timed log safe point.1 point.2.2]
  exact ⟨Cleared.counted, Counted.cleared⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
