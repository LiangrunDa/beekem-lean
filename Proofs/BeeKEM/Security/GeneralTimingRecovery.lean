module

public import Proofs.BeeKEM.Security.GeneralTimingClock
public import Proofs.BeeKEM.Security.GeneralRecoveryPosts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k c d e r : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x u : User m} {s : View}

structure AtLeak (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (front back : List (Query (User m))) (r : Nat) : Prop extends Moment g front x s back r where
  split : qs = front ++ Query.compromise x s :: back

theorem Timeline.locate (time : Timeline g qs) (leak : Query.compromise x s ∈ qs) :
    ∃ left right cut, AtLeak g qs x s left right cut := by
  obtain ⟨left, right, split⟩ := List.append_of_mem leak
  obtain ⟨cut, step⟩ := time left x s right split
  exact ⟨left, right, cut, step, split⟩

namespace AtLeak

variable (atLeak : AtLeak g qs x s front back r)

include atLeak

theorem leak : Query.compromise x s ∈ qs := by
  rw [atLeak.split]
  simp

theorem update_iff : Query.update u e ∈ qs ↔
    Query.update u e ∈ front ∨ Query.update u e ∈ back := by
  rw [atLeak.split]
  simp

theorem challenge_iff {ctr : Nat} : Query.challenge u ctr e ∈ qs ↔
    Query.challenge u ctr e ∈ front ∨ Query.challenge u ctr e ∈ back := by
  rw [atLeak.split]
  simp

theorem sent_iff (pos : 0 < e) (up : Query.update u e ∈ qs) :
    Query.update u e ∈ front ↔ e < r :=
  ⟨fun h ↦ atLeak.earlier u e h pos, fun lt ↦ (atLeak.update_iff.mp up).resolve_right
    fun after ↦ lt.not_ge (atLeak.later u e after pos).1⟩

theorem after_iff (pos : 0 < e) (up : Query.update u e ∈ qs) :
    Query.update u e ∈ back ↔ r ≤ e :=
  ⟨fun h ↦ (atLeak.later u e h pos).1, fun le ↦ (atLeak.update_iff.mp up).resolve_left
    fun before ↦ le.not_gt (atLeak.earlier u e before pos)⟩

theorem seen_iff (pos : 0 < e) (up : Query.update x e ∈ qs) :
    e ∈ s ↔ e < r :=
  ⟨atLeak.inside e, fun le ↦ atLeak.owned e ((atLeak.sent_iff pos up).mpr le) pos⟩

theorem recovery_iff : Recovery g qs x s e ↔ 0 < e ∧ Query.update x e ∈ back := by
  constructor
  · intro h
    exact ⟨h.1, (atLeak.update_iff.mp h.2.1).resolve_left fun prior ↦
      h.unseen (atLeak.owned e prior h.1)⟩
  · rintro ⟨pos, up⟩
    exact ⟨pos, atLeak.update_iff.mpr (.inr up),
      fun _ seen _ ↦ (atLeak.later x e up pos).2 rfl seen⟩

theorem recovery_view (h : Recovery g qs x s e) : r ≤ e ∧ s ⊆ g.past e := by
  obtain ⟨le, later⟩ := atLeak.later _ _ (atLeak.recovery_iff.mp h).2 h.1
  exact ⟨le, later rfl⟩

theorem recoveryOps_eq :
    recoveryOps g qs x s = (Scan.updateIds back).filter fun i ↦
      0 < i ∧ (x,i) ∈ Scan.updates back := by
  ext i
  rw [mem_recoveryOps, atLeak.recovery_iff, Finset.mem_filter, Scan.mem_updateIds, Scan.mem_updates]
  exact ⟨fun h ↦ ⟨⟨x, h.2⟩, h⟩, And.right⟩

theorem restored_view (h : Restored g qs x s d) : r ≤ d ∧ s ⊆ g.past d := by
  obtain ⟨e, found, mem⟩ := h
  obtain ⟨later, all⟩ := atLeak.recovery_view (firstRecovery_spec found)
  refine ⟨later.trans ((Finset.mem_insert.mp mem).elim Eq.le (fun old ↦ (g.ranked old).le)), ?_⟩
  exact fun _ seen ↦ before_of_before_at (all seen) mem

theorem restored_iff (log : EntryLog g qs) :
    Restored g qs x s d ↔ ∃ j ∈ g.atEvent d, 0 < j ∧ Query.update x j ∈ back := by
  constructor
  · rintro ⟨j, first, mem⟩
    exact ⟨j, mem, atLeak.recovery_iff.mp (firstRecovery_spec first)⟩
  · rintro ⟨j, mem, h⟩
    obtain ⟨i, found, prior⟩ := (atLeak.recovery_iff.mpr h).first log
    exact ⟨i, found, g.event_subset (g.event_closed _) mem prior⟩

theorem restored_later (h : Restored g qs x s d) (point : Checkpoint qs d) :
    IsUpdate back d ∧ Asked back d := by
  obtain ⟨le, _⟩ := atLeak.restored_view h
  obtain ⟨⟨a, ctr, ask⟩, pos, b, up⟩ := point
  exact ⟨⟨b, (atLeak.after_iff pos up).mpr le⟩,
    ⟨a, ctr, (atLeak.challenge_iff.mp ask).resolve_left fun earlier ↦
      le.not_gt (atLeak.requested _ _ _ earlier pos)⟩⟩

theorem early_iff (log : EntryLog g qs) (safe : BeePred g k qs) (point : Checkpoint qs d)
    (seen : ∃ o ∈ s, IsUpdate qs o) :
    Early g qs d s ↔ s ⊆ g.past d :=
  ⟨fun early ↦ (atLeak.restored_view (early.first log safe point atLeak.leak seen)).2,
    fun sub _ mem _ ↦ sub mem⟩

end AtLeak

def nextRotation (x : User m) (back : List (Query (User m))) : Option Nat :=
  let rows := (Scan.updateIds back).filter fun i ↦ 0 < i ∧ (x,i) ∈ Scan.updates back
  if used : rows.Nonempty then some (rows.min' used) else none

theorem AtLeak.first_eq (atLeak : AtLeak g qs x s front back r) :
    firstRecovery g qs x s = nextRotation x back := by
  unfold firstRecovery nextRotation
  rw [atLeak.recoveryOps_eq]

theorem Timeline.early_iff (time : Timeline g qs) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs d) (leak : Query.compromise x s ∈ qs)
    (seen : ∃ o ∈ s, IsUpdate qs o) : Early g qs d s ↔ s ⊆ g.past d := by
  obtain ⟨_, _, _, atLeak⟩ := time.locate leak
  exact atLeak.early_iff log safe point seen

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
