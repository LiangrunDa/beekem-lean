module

public import Proofs.BeeKEM.Security.GeneralLevels
public import Proofs.BeeKEM.Security.NetworkDepth

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t : Tree U P}
  {N : Network U P} {all s : View} {issued : Nat → P.PK → Prop}
  {i : Nat} {ms : List (Message U P)}

structure LevelLog (N : Network U P) (all : View) (issued : Nat → P.PK → Prop) : Prop where
  initial : issued 0 N.initial
  add : ∀ i ∈ all, ∀ x p, N.msg i = .add x p → issued 0 p
  update : ∀ i ∈ all, ∀ x m ds, N.msg i = .update x m ds →
    PathLevels issued m ∧ m.layers.length = (N.materialize (N.dag.past i)).depth

namespace Levels

theorem one (h : Levels issued t) (log : LevelLog N all issued) (hi : i ∈ all) :
    Levels issued (Batch.applyOne t (N.msg i)) := by
  cases eq : N.msg i with
  | add x p =>
    rw [Batch.applyOne]
    split
    · exact h.add x (log.add i hi x p eq)
    · exact h
  | remove u _ => exact h.remove u
  | update u m ds => exact h.splice u ds (log.update i hi u m ds eq).1

theorem pass (h : Levels issued t) (log : LevelLog N all issued)
    (src : ∀ a ∈ ms, ∃ i ∈ all, N.msg i = a) : Levels issued (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact h
  | cons a ms ih =>
    obtain ⟨j, hj, rfl⟩ := src a (List.mem_cons_self ..)
    exact ih (h.one log hj) fun b hb ↦ src b (List.mem_cons_of_mem _ hb)

theorem reorder (h : Levels issued t) (xs : List U) : Levels issued (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons u xs ih =>
    apply ih (t := Batch.reinsert t u)
    unfold Batch.reinsert
    split
    · exact h
    · rename_i p hp
      exact h.splice u [] ⟨h.key hp, by simp⟩

theorem reblank (h : Levels issued t) (xs : List U) : Levels issued (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons u _ ih => exact ih (h.remove u)

omit [DecidableEq U] in
theorem finish (h : Levels issued t) : Levels issued (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank h.1 h.2.1
  | .leaf .. => exact blank h (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem merge (h : Levels issued t) (log : LevelLog N all issued)
    (src : ∀ a ∈ ms, ∃ i ∈ all, N.msg i = a) : Levels issued (Batch.merge t ms) :=
  (((h.pass log src).reorder _).reblank _).finish

end Levels

namespace LevelLog

theorem at_event (log : LevelLog N all issued) (hi : i ∈ all)
    (h : Levels issued (N.materialize (N.dag.past i))) :
    Levels issued (N.materialize (N.dag.atEvent i)) := by
  rw [Network.at_event]
  cases eq : N.msg i with
  | add x p => exact h.add x (log.add i hi x p eq)
  | remove u _ => exact h.remove u
  | update u m ds =>
    obtain ⟨path, len⟩ := log.update i hi u m ds eq
    exact h.install (materialize_fits _ _).perfect u path len

theorem materialize (log : LevelLog N all issued) (sub : s ⊆ all) :
    Levels issued (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have prev := ih _ lt (lt.1.trans sub)
      by_cases event : ∃ i ∈ s, s = N.dag.atEvent i
      · obtain ⟨i, hi, eq⟩ := event
        rw [eq, N.dag.prior_event] at prev
        rw [eq]
        exact log.at_event (sub hi) prev
      have fork : N.dag.Fork s := ⟨hs, fun i hi he ↦ event ⟨i, hi, he⟩⟩
      rw [Network.at_fork fork]
      apply prev.merge log
      intro a ha
      obtain ⟨j, hj, rfl⟩ := N.mem_payload.mp ha
      exact ⟨j, sub (N.dag.batch_sub s hj), rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact Levels.create _ log.initial

theorem of_honest {K : Keys P} {ops : Nat → Action U P} (honest : N.Honest K ops all)
    (init : issued 0 N.initial)
    (add : ∀ i ∈ all, ∀ u x p, ops i = .add u x p → issued 0 p)
    (up : ∀ i ∈ all, ∀ u τ, ops i = .update u τ →
      ∀ d ≤ (N.materialize (N.dag.past i)).depth, issued d (τ.key d)) :
    LevelLog N all issued where
  initial := init
  add i hi x p eq := by
    rw [(honest i hi).2] at eq
    cases ha : ops i with
    | add u y q =>
      rw [ha, Action.send] at eq
      obtain ⟨rfl, rfl⟩ := Message.add.inj eq
      exact add _ hi _ _ _ ha
    | _ => simp [ha, Action.send] at eq
  update i hi u m ds eq := by
    rw [(honest i hi).2] at eq
    cases ha : ops i with
    | update x τ =>
      rw [ha, Action.send] at eq
      obtain ⟨rfl, rfl, rfl⟩ := Message.update.inj eq
      have pf := (materialize_fits N (N.dag.past i)).perfect
      exact ⟨PathLevels.plan pf K x (up i hi x τ ha), Tree.plan_length pf x⟩
    | _ => simp [ha, Action.send] at eq

end LevelLog
end Proofs.BeeKEM.Security
