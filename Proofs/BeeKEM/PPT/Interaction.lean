module

public import Proofs.BeeKEM.Security.SelectCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Interaction

open Live.Wide.Select.Meter (Actor)

structure State (U S σ : Type) where
  st : S
  actor : σ
  counter : Nat
  log : List (Query U)
  autoWin : Bool

variable {U Ω S R σ : Type} (G : Game U Ω S R) (C : Actor U R σ)
    (κ : Nat) (w : Nat → Bool) (ω : Ω)

def boot : State U S σ :=
  let init := G.init κ ω
  ⟨init.1, (C.boot init.2).value, 0, [], false⟩

def step (s : State U S σ) : State U S σ :=
  match (C.move s.actor).value with
  | .inl _ => s
  | .inr r =>
    let a := G.call κ ω s.st r (if r.cost = 0 then none else some (w s.counter))
    ⟨a.state, (C.resume s.actor a.reply).value, s.counter + r.cost,
      s.log ++ [r.record a], s.autoWin || a.autoWin⟩

def finish (s : State U S σ) : Transcript U :=
  ⟨G.graph s.st, s.log, Actor.final (C.move s.actor).value, s.autoWin⟩

theorem step_of_stop {s : State U S σ} {b : Bool} (stop : (C.move s.actor).value = .inl b) :
    step G C κ w ω s = s := by
  simp [step, stop]

theorem iterate_of_stop {s : State U S σ} {b : Bool} (stop : (C.move s.actor).value = .inl b)
    (d : Nat) : (step G C κ w ω)^[d] s = s :=
  Function.iterate_fixed (step_of_stop G C κ w ω stop) d

def State.attach (s : State U S σ) (t : Transcript U) : Transcript U :=
  {t with log := s.log ++ t.log, autoWin := s.autoWin || t.autoWin}

theorem execute_eq (s : State U S σ) (d : Nat) :
    finish G C ((step G C κ w ω)^[d] s) =
      s.attach (G.execute κ ω w s.counter s.st (C.compile d s.actor)) := by
  induction d generalizing s with
  | zero => simp [finish, State.attach, Actor.compile, Game.execute]
  | succ d ih =>
    cases move : (C.move s.actor).value with
    | inl b =>
      rw [iterate_of_stop G C κ w ω move]
      simp [finish, State.attach, Actor.compile, move, Game.execute, Actor.final]
    | inr r =>
      rw [Function.iterate_succ_apply, ih]
      simp [step, move, Actor.compile, Game.execute, State.attach, Transcript.record,
        Bool.or_assoc]

theorem run_eq (d : Nat) :
    finish G C ((step G C κ w ω)^[d] (boot G C κ ω)) = G.run (C.player d) κ w ω := by
  rw [execute_eq]
  simp [boot, State.attach, Game.run, Actor.player]

theorem after_stop (d e : Nat) {b : Bool}
    (stop : (C.move ((step G C κ w ω)^[d] (boot G C κ ω)).actor).value = .inl b) :
    G.run (C.player (d + e)) κ w ω = G.run (C.player d) κ w ω := by
  rw [← run_eq, ← run_eq, Nat.add_comm d e, Function.iterate_add_apply,
    iterate_of_stop G C κ w ω stop]

private theorem count_append (log : List (Query U)) (r : Request U) (a : Answer S R) :
    challengeCount (log ++ [r.record a]) = challengeCount log + r.cost := by
  cases r <;> simp [challengeCount, Request.record, Request.cost, Query.isChallenge]

theorem step_bounds (s : State U S σ) (d : Nat)
    (count : s.counter = challengeCount s.log) (length : s.log.length ≤ d)
    (reach : C.Reached s.log.length s.actor) :
    let t := step G C κ w ω s
    t.counter = challengeCount t.log ∧ t.counter ≤ t.log.length ∧ t.log.length ≤ d + 1 ∧
      C.Reached t.log.length t.actor := by
  intro t
  suffices eq : t.counter = challengeCount t.log ∧ t.log.length ≤ d + 1 ∧
      C.Reached t.log.length t.actor from
    ⟨eq.1, eq.1.le.trans List.countP_le_length, eq.2⟩
  unfold t step
  cases move : (C.move s.actor).value with
  | inl b => exact ⟨count, Nat.le_succ_of_le length, reach⟩
  | inr r =>
    simp only [count_append, count, List.length_append, List.length_singleton, true_and]
    exact ⟨Nat.succ_le_succ length, .after reach move _⟩

theorem bounds (d : Nat) :
    let s := (step G C κ w ω)^[d] (boot G C κ ω)
    s.counter = challengeCount s.log ∧ s.counter ≤ s.log.length ∧ s.log.length ≤ d ∧
      C.Reached s.log.length s.actor := by
  induction d with
  | zero => exact ⟨rfl, le_rfl, le_rfl, .start (G.init κ ω).2⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact step_bounds G C κ w ω _ d ih.1 ih.2.2.1 ih.2.2.2

end Proofs.BeeKEM.Security.PPT.Interaction
