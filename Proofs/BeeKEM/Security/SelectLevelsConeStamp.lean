module

public import Proofs.BeeKEM.Security.SelectLevelsConeTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

abbrev Stamp (m : Nat) := Nat → Option (View × Option (Roster.Event (User m)))

def stamp (c : Nat) (t : Transcript (User m)) : Stamp m :=
  fun j ↦ if j ∈ t.dag.atEvent c then some (t.dag.past j,Roster.eventAt t.log j) else none

theorem record (same : stamp c t = stamp c r) (mem : j ∈ t.dag.atEvent c) :
    t.dag.past j = r.dag.past j ∧ Roster.eventAt t.log j = Roster.eventAt r.log j := by
  have eq := congrFun same j
  simp only [stamp,ite_eq_left mem] at eq
  split at eq
  · exact Prod.mk.inj (Option.some.inj eq)
  contradiction

theorem view_eq (same : stamp c t = stamp c r) : t.dag.atEvent c = r.dag.atEvent c := by
  rw [DAG.atEvent,DAG.atEvent,(record same (mem_insert_self ..)).1]

theorem past_eq (same : stamp c t = stamp c r) : SamePast t.dag r.dag (t.dag.atEvent c) :=
  fun _ mem ↦ (record same mem).1

theorem creator_eq (same : stamp c t = stamp c r) :
    Roster.creator t.dag t.log c = Roster.creator r.dag r.log c := by
  have low : Roster.first t.dag c = Roster.first r.dag c := by
    have sameMin {s v : View} (eq : s = v) (a : s.Nonempty) (b : v.Nonempty) :
        s.min' a = v.min' b := by subst v; rfl
    exact sameMin (view_eq same) _ _
  rw [Roster.creator,Roster.creator,← low,(record same (Roster.first_mem t.dag c)).2]

variable {L : Type} [DecidableEq L] (z : HeaderLog.Tags L m q h)

theorem action_eq (same : stamp c t = stamp c r) (mem : j ∈ t.dag.atEvent c) :
    HeaderLog.action z t.log j = HeaderLog.action z r.log j := by
  rw [HeaderLog.action,HeaderLog.action,(record same mem).2]

theorem replay_eq (same : stamp c t = stamp c r)
    (found : HeaderLog.founder t.dag t.log = HeaderLog.founder r.dag r.log)
    (n : Nat) : ∀ j ∈ t.dag.atEvent c,
      HeaderLog.replay z t.dag t.log n j = HeaderLog.replay z r.dag r.log n j := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro j mem
    simp only [HeaderLog.replay]
    split
    · rename_i eq
      subst j
      have sub := t.dag.event_closed c _ mem
      rw [action_eq z same mem,← (record same mem).1]
      exact congrArg (fun tree ↦ Action.send (Header.keys L) tree (HeaderLog.action z r.log (n+1)))
        (materialize_eq
        (N := HeaderLog.network z t.dag t.log (HeaderLog.replay z t.dag t.log n))
        (N' := HeaderLog.network z r.dag r.log (HeaderLog.replay z r.dag r.log n))
        found (congrArg (fun x ↦ z (init x)) found)
        ((past_eq same).sub sub) (fun a ha ↦ ih a (sub ha)))
    exact ih _ mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
