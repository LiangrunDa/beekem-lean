module

public import Proofs.BeeKEM.Security.LiveDerived

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n q : Nat} [DecidableEq U]
    {A : Game.Player U (Controller.Reply n (Reply U P))}
    {roots : Public.Root U P → Prop}

namespace Public

variable (I : Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat) (w : Nat → Bool)
    (s : State U P) (j : Nat) {a : Strategy U (Controller.Reply n (Reply U P))}

theorem redirect_bound (h : a.Within q) : (redirect I g k w s j a).Within q := by
  induction a generalizing s j q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ m => exact fun _ ↦ ih _ _ _ (h _)

theorem redirect_follows {J : Inputs U P} {b : State U P}
    (h : J.FollowsRoots k roots b a) : J.FollowsRoots k roots b (redirect I g k w s j a) := by
  induction a generalizing b s j with
  | stop => trivial
  | ask r next ih => exact ⟨h.1, fun _ ↦ ih _ _ _ (h.2 _)⟩

end Public

namespace Data

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)

theorem adapt_bound (x : Ω) (w : Nat → Bool) (queries : Game.QueryBound A q) :
    Game.QueryBound (D.adapt f k x w A) q :=
  fun _ ↦ Public.redirect_bound _ _ _ _ _ _ (queries _)

theorem adapt_multi (x : Ω) (w : Nat → Bool)
    (many : (D.publicInputs x).Multi k A roots) :
    (D.publicInputs x).Multi k (D.adapt f k x w A) roots :=
  Public.redirect_follows _ _ _ _ _ _ many

variable (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem adapt_execute (j : Nat) (st : Controller.State U (State U Ω P) × Nat)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1)
    (a : Strategy U (Controller.Reply n (Reply U P))) :
    let raw := D.controller.source.game
    let converted := (D.derived f).game
    let p := Public.redirect (D.publicInputs ω.1) (f ω.1) k w (project st.1) j a
    converted.execute k ω w j st a = raw.execute k ω w j st p ∧
    converted.finish k ω w j st a = raw.finish k ω w j st p := by
  induction a generalizing j st with
  | stop => exact ⟨rfl, rfl⟩
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let ans := D.controller.source.game.call k ω st r v
    have progress := D.call_progress k ω st r v
    obtain ⟨state, recorded, auto, reply⟩ := D.derived_step f k ω st r (w j)
    dsimp only [Public.redirect, Game.execute, Game.finish, Transcript.record]
    rw [state, recorded, auto, reply, D.projected_op k ω st r src seed,
      D.call_state k ω st r v src seed]
    obtain ⟨transcript, finish⟩ := ih _ (j + r.cost) ans.state (progress.sourced src)
      (progress.seed.trans seed)
    rw [transcript, finish]
    exact ⟨rfl, rfl⟩

variable (A : Game.Player U (Controller.Reply n (Reply U P)))

theorem adapt_run : (D.derived f).game.run A k w ω =
    D.controller.source.game.run (D.adapt f k ω.1 w A) k w ω :=
  (D.adapt_execute f k ω w 0 (D.controller.source.game.init k ω).1 (D.empty_sourced ω.1) rfl
    (A (D.controller.source.game.init k ω).2)).1

theorem adapt_state : (D.derived f).game.finalState A k w ω =
    D.controller.source.game.finalState (D.adapt f k ω.1 w A) k w ω :=
  (D.adapt_execute f k ω w 0 (D.controller.source.game.init k ω).1 (D.empty_sourced ω.1) rfl
    (A (D.controller.source.game.init k ω).2)).2

theorem adapt_final : D.derivedFinal f A k w ω =
    D.controller.final (D.adapt f k ω.1 w A) k w ω := by
  rw [derivedFinal, D.adapt_state]
  rfl

theorem derived_correct (ok : ∀ e ∈ (D.derivedFinal f A k w ω).calls, e.ok) :
    (D.derivedFinal f A k w ω).Correct ∧ ((D.derived f).game.run A k w ω).autoWin = false := by
  rw [D.adapt_final] at ok ⊢
  rw [D.adapt_run]
  exact D.final_correct k ω w _ ok

theorem derived_locate (bad : ¬ (D.derivedFinal f A k w ω).Correct ∨
      ((D.derived f).game.run A k w ω).autoWin = true) :
    let y := D.derivedFinal f A k w ω
    ∃ j < y.calls.length, y.ErrorAt j := by
  rw [D.adapt_final] at bad ⊢
  rw [D.adapt_run] at bad
  exact D.locate k ω w _ bad

end Data
end Proofs.BeeKEM.Security.Live
