module

public import Proofs.BeeKEM.Security.GeneralRosterMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U : Type} {P : Suite} {g : DAG} {qs : List (Query U)}
  {i j r : Nat} {s : View} {a x : U}

namespace Roster

theorem add_log : (i,Event.add a x) ∈ events qs ↔ Query.add a x i ∈ qs := by
  rw [events, List.mem_filterMap]
  constructor
  · rintro ⟨q, mem, eq⟩
    cases q <;> simp [item] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact mem
  · exact fun h ↦ ⟨_, h, rfl⟩

theorem update_log : (i,Event.update x) ∈ events qs ↔ Query.update x i ∈ qs := by
  rw [events, List.mem_filterMap]
  constructor
  · rintro ⟨q, mem, eq⟩
    cases q <;> simp [item] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact mem
  · exact fun h ↦ ⟨_, h, rfl⟩

variable [DecidableEq U] {y : BeeKEM.Sample U P}

theorem Aligned.add_iff (log : Aligned y g qs) (mem : i ∈ y.seen) :
    (∃ a, Query.add a x i ∈ qs) ↔ (y.net.msg i).Adds x := by
  simp only [← add_log, log.records i (log.positive _ mem), mem, true_and]
  rw [(y.honest _ mem).2]
  cases y.ops i <;> simp [erase, Action.send, Message.Adds, eq_comm]

theorem Aligned.rotate_iff (log : Aligned y g qs) (mem : i ∈ y.seen) :
    Query.update x i ∈ qs ↔ (y.net.msg i).Rotates x := by
  rw [← update_log, log.records i (log.positive _ mem), (y.honest _ mem).2]
  cases y.ops i <;> simp [erase, Action.send, Message.Rotates, mem, eq_comm]

theorem Aligned.publicLog (log : Aligned y g qs) : Archive.PublicLog y g qs :=
  ⟨log.graph, fun _ mem _ ↦ log.rotate_iff mem⟩

end Roster

variable [DecidableEq U] {y : BeeKEM.Sample U P}

namespace Wide.Select.Scan

def personalEvents (qs : List (Query U)) (s : View) (x : U) : View :=
  added qs s x ∪ s.filter fun i ↦ (x,i) ∈ updates qs

theorem mem_personalEvents :
    i ∈ personalEvents qs s x ↔ i ∈ s ∧ ((∃ a, Query.add a x i ∈ qs) ∨ Query.update x i ∈ qs) := by
  rw [personalEvents, Finset.mem_union, mem_added, Finset.mem_filter, mem_updates]
  tauto

def issuedAfter (qs : List (Query U)) (s : View) (x : U) (i : Nat) : Nat :=
  ((personalEvents qs s x).filter (i < ·)).card

theorem later_le : later qs s x i ≤ issuedAfter qs s x i := by
  rw [later_eq, issuedAfter]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨rot, late⟩ := Finset.mem_filter.mp hj
  obtain ⟨mem, up⟩ := mem_rotations.mp rot
  exact Finset.mem_filter.mpr ⟨mem_personalEvents.mpr ⟨mem, .inr up⟩, late⟩

theorem after_adds : issuedAfter qs s x (lastAdd qs s x) = later qs s x (lastAdd qs s x) := by
  apply le_antisymm _ later_le
  rw [later_eq, issuedAfter]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨event, late⟩ := Finset.mem_filter.mp hj
  obtain ⟨mem, add | up⟩ := mem_personalEvents.mp event
  · exact (late.not_ge (Finset.le_sup (f := id) (mem_added.mpr ⟨mem, add⟩))).elim
  · exact Finset.mem_filter.mpr ⟨mem_rotations.mpr ⟨mem, up⟩, late⟩

end Wide.Select.Scan

namespace Roster.Aligned

open Wide.Select.Scan

theorem issued_iff (log : Aligned y g qs) (sub : s ⊆ y.seen) :
    i+1 ∈ y.net.issued s x ↔ i ∈ personalEvents qs s x := by
  rw [issued_succ_iff, mem_personalEvents]
  refine and_congr_right fun hi ↦ ?_
  rw [log.add_iff (sub hi), log.rotate_iff (sub hi)]

theorem issued_after (log : Aligned y g qs) (sub : s ⊆ y.seen) (r : Nat) :
    ((y.net.issued s x).filter (r+1 < ·)).card = issuedAfter qs s x r := by
  have sets : (y.net.issued s x).filter (r+1 < ·) =
      ((personalEvents qs s x).filter (r < ·)).image Nat.succ := by
    ext j
    cases j with
    | zero => simp
    | succ i =>
      simp only [Finset.mem_filter, log.issued_iff sub, Finset.mem_image, Nat.succ.injEq,
        exists_eq_right, Nat.succ_lt_succ_iff]
  rw [sets, Finset.card_image_of_injective _ Nat.succ_injective, issuedAfter]

theorem issued_positive (log : Aligned y g qs) (sub : s ⊆ y.seen) :
    ((y.net.issued s x).filter (0 < ·)).card = issuedAfter qs s x 0 := by
  rw [← log.issued_after sub 0]
  congr 1
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun mem ↦ ?_
  cases j with
  | zero => simp
  | succ i =>
    have pos := log.positive _ (sub (issued_succ_iff.mp mem).1)
    exact iff_of_true (Nat.succ_pos _) (Nat.succ_lt_succ pos)

end Roster.Aligned
end Proofs.BeeKEM.Security.Live
