module

public import Proofs.BeeKEM.Security.PhaseCostGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

namespace Rule

variable {U R σ Ω S : Type} (G : Rule U R)

def prune : Strategy U R → Strategy U R
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦
      if (G.accepts r y).value then prune (next y) else .stop false

def filter (A : Game.Player U R) : Game.Player U R :=
  fun y ↦ if (G.ready y).value then G.prune (A y) else .stop false

theorem none_state (A : Actor U R σ) (q : Nat) :
    (G.actor A).compile q Option.none = .stop false := by cases q <;> rfl

theorem some_state (A : Actor U R σ) (q : Nat) (s : σ) :
    (G.actor A).compile q (some s) = G.prune (A.compile q s) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [Actor.compile,Actor.compile]
    cases act : (A.move s).value with
    | inl b =>
      simp only [actor,move,act,prune]
    | inr r =>
      change (match (A.move s).value with
        | .inl b => Strategy.stop b
        | .inr a => .ask a (fun y ↦ (G.actor A).compile q (G.continueAt A s y).value)) = _
      rw [act]
      simp only [prune,Strategy.ask.injEq,true_and]
      funext y
      simp only [continueAt,act]
      split
      · exact ih _
      · exact G.none_state A q

theorem actor_eq (A : Actor U R σ) (q : Nat) :
    (G.actor A).player q = G.filter (A.player q) := by
  funext y
  change (G.actor A).compile q (G.start A y).value = _
  simp only [start,filter]
  split
  · exact G.some_state A q _
  · exact G.none_state A q

theorem within {a : Strategy U R} {q : Nat} (ok : a.Within q) : (G.prune a).Within q := by
  induction a generalizing q with
  | stop => rw [prune]; trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [prune]
      intro y
      dsimp only
      split
      · exact ih y (ok y)
      · trivial

theorem queryBound {A : Game.Player U R} {q : Nat} (ok : Game.QueryBound A q) :
    Game.QueryBound (G.filter A) q := by
  intro y
  unfold filter
  split
  · exact G.within (ok y)
  · trivial

structure Sound (M : Game U Ω S R) : Prop where
  ready : ∀ k ω, (G.ready (M.init k ω).2).value = true
  accepts : ∀ k ω s r b,
    (G.accepts r (M.call k ω s r (if r.cost = 0 then none else some b)).reply).value = true

namespace Sound

variable {G} {M : Game U Ω S R} (ok : G.Sound M)

include ok

theorem agree (k : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (s : S) (a : Strategy U R) :
    M.execute k ω w j s (G.prune a) = M.execute k ω w j s a ∧
    M.finish k ω w j s (G.prune a) = M.finish k ω w j s a := by
  induction a generalizing j s with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let y := M.call k ω s r (if r.cost = 0 then none else some (w j))
    have eq := ih y.reply (j+r.cost) y.state
    simp only [prune, Game.execute,Game.finish,ok.accepts,↓reduceIte]
    exact ⟨congrArg (fun a ↦ a.record r y) eq.1,eq.2⟩

theorem run (A : Game.Player U R) (k : Nat) (w : Nat → Bool) (ω : Ω) :
    M.run (G.filter A) k w ω = M.run A k w ω := by
  simp only [Game.run,filter,ok.ready,↓reduceIte]
  exact (ok.agree _ _ _ _ _ _).1

theorem final (A : Game.Player U R) (k : Nat) (w : Nat → Bool) (ω : Ω) :
    M.finalState (G.filter A) k w ω = M.finalState A k w ω := by
  simp only [Game.finalState,filter,ok.ready,↓reduceIte]
  exact (ok.agree _ _ _ _ _ _).2

theorem actor_run (A : Actor U R σ) (q k : Nat) (w : Nat → Bool) (ω : Ω) :
    M.run ((G.actor A).player q) k w ω = M.run (A.player q) k w ω := by
  rw [G.actor_eq,ok.run]

theorem actor_final (A : Actor U R σ) (q k : Nat) (w : Nat → Bool) (ω : Ω) :
    M.finalState ((G.actor A).player q) k w ω = M.finalState (A.player q) k w ω := by
  rw [G.actor_eq,ok.final]

end Sound
end Rule

end Proofs.BeeKEM.Security.Live.Phase.Guard
