module

public import Proofs.BeeKEM.Security.GeneralTimingDuties
public import Proofs.BeeKEM.Security.GeneralRecoveryObserved

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

def Stamped (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View) (j : Nat) : Prop :=
  ∃ c, Checkpoint qs c ∧ Received g qs x s c ∧ j ∈ g.atEvent c

def Boundary (g : DAG) (qs : List (Query (User m))) (d : Nat) (x : User m) (s : View) : Prop :=
  ∀ p ∈ g.atEvent d, ∀ a, Query.update a p ∈ qs → ¬ Received g qs x s p →
    ∀ u ∈ g.past p, ∀ b, b ≠ a → b ≠ x → Query.update b u ∈ qs →
      Archive.LastRotation g qs p b u → Received g qs x s u → Stamped g qs x s u

theorem before_of_received (old : Received g qs x s d) (sub : e ∈ g.atEvent d) :
    Received g qs x s e :=
  fun _ mem ↦ old _ (g.event_subset (g.event_closed d) sub mem)

theorem Stamped.down (h : Stamped g qs x s d) (past : e ∈ g.past d) :
    Stamped g qs x s e := by
  obtain ⟨c, point, before, mem⟩ := h
  exact ⟨c, point, before, Finset.mem_insert_of_mem (before_of_before_at past mem)⟩

theorem Boundary.of_received (before : Received g qs x s d) : Boundary g qs d x s :=
  fun _ mem _ _ newer ↦ (newer (before_of_received before mem)).elim

theorem cross_author (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (pos : 0 < d) (up : IsUpdate qs d) (post : ¬ Received g qs x s d)
    (old : Query.update b e ∈ qs) (last : Archive.LastRotation g qs d b e)
    (prior : Received g qs x s e) : b ≠ x := by
  rintro rfl
  apply post
  intro j mem sent
  have seen := prior e (Finset.mem_insert_self ..) old
  have pj := (log.toActual.event pos up).pos j mem
  exact log.prefix (log.toActual.snapshot leak) seen old pj sent (last.2 _ mem sent)

theorem Boundary.stamp (bound : Boundary g qs (i.val+1) x s)
    (log : EntryLog g qs) (leak : Query.compromise x s ∈ qs)
    (point : Checkpoint qs (i.val+1)) (path : Depends g qs i j)
    (old : Received g qs x s (j.val+1)) : Stamped g qs x s (j.val+1) := by
  induction path with
  | refl => exact ⟨_, point, old, Finset.mem_insert_self ..⟩
  | @tail y z prev step ih =>
    by_cases before : Received g qs x s (y.val+1)
    · exact (ih before).down step.before
    obtain ⟨u, v, sent, ne, mem, up, last⟩ := step
    have other := cross_author log leak (Nat.succ_pos _) ⟨u, sent⟩ before up last old
    exact bound _ (Depends.in_view prev) u sent before _ mem v ne other up last old

theorem no_restore (before : Received g qs x s d) : ¬ Restored g qs x s d := by
  rintro ⟨u, found, mem⟩
  have early := firstRecovery_spec found
  exact early.unseen (before _ mem early.2.1)

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
