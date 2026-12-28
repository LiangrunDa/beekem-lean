module

public import Proofs.BeeKEM.Security.SelectLevelsNamesSend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

theorem rows {U V : Type} (e : U ↪ V) (b : Message U P) :
    HeaderLog.rows (msg e b) = HeaderLog.rows b := by cases b <;> rfl

open HeaderLog

variable (eq : Same f (i.val+1) t r) (first : Replay.RealLog q hh k t)
    (second : Replay.RealLog q hh k' r) (one : IsUpdate t.log (i.val+1))
    (two : IsUpdate r.log (i.val+1))

include eq first second one two

theorem Same.replay (n : Nat) (mem : j ∈ t.dag.atEvent (i.val+1)) (le : j ≤ n) :
    msg f.toEmbedding (HeaderLog.replay (addr q h f) t.dag t.log n j) =
      HeaderLog.replay (m := m) (q := q) (h := h) id r.dag r.log n j := by
  induction n generalizing j with
  | zero => exact ((positive first one mem).not_ge le).elim
  | succ n ih =>
    rcases lt_or_eq_of_le le with lt | rfl
    · rw [HeaderLog.earlier _ _ _ _ lt,HeaderLog.earlier _ _ _ _ lt]
      exact ih mem (Nat.le_of_lt_succ lt)
    rw [HeaderLog.now,HeaderLog.now,← eq.graph _ mem]
    let N := network (addr q h f) t.dag t.log (HeaderLog.replay (addr q h f) t.dag t.log n)
    let R := network (q := q) (h := h) (id : Address m q h → _) r.dag r.log
      (HeaderLog.replay (q := q) (h := h) id r.dag r.log n)
    have sub := t.dag.event_closed (i.val+1) _ mem
    have initEq : N.initial = R.initial := congrArg (init (q := q) (h := h)) eq.founder
    have past := materialize_eq f.toEmbedding (N := N) (N' := R) eq.founder initEq
      (eq.graph.sub sub) (fun _ ha ↦ ih (sub ha) (Nat.le_of_lt_succ (t.dag.ranked ha)))
    rw [← past]
    exact send (materialize_fits N _).perfect (height first one mem N)
      (Cone.action_at first one mem).symm (Cone.action_at second two (eq.view ▸ mem)).symm
      (eq.action _ mem)

theorem Same.peers (mem : j ∈ t.dag.atEvent (i.val+1)) :
    peerRows (addr q h f) t.dag t.log j = peerRows (q := q) (h := h) id r.dag r.log j := by
  rw [peerRows,peerRows,← eq.replay first second one two (q+1) mem
    ((Cone.le_event mem).trans i.isLt),rows]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
