module

public import Proofs.BeeKEM.Security.VisibleRouteQuiet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

open Agreement IdealSecret SingleChallenge
open Wide.Select.Meter (Actor)

variable {U Ω σ : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Data U Ω P n) (f : Transform Ω n) (A B : Actor U (Response U P n) σ)

local notation "G" => Source.game (D.derived f)

theorem same_run (boot : B.boot = A.boot) (move : B.move = A.move)
    (agree : ∀ s (st : Backend U Ω P) k r (b : Bool) (ω : Coins Ω (Bits n)),
      D.Sourced st.1.1 → (A.move s).value = .inr r →
        B.resume s ((G).call k ω st r (resulting r b)).reply =
          A.resume s ((G).call k ω st r (resulting r b)).reply)
    (l k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    (G).run (B.player l) k w ω = (G).run (A.player l) k w ω := by
  have execute (d j : Nat) (s : σ) (st : Backend U Ω P) (src : D.Sourced st.1.1) :
      (G).execute k ω w j st (B.compile d s) = (G).execute k ω w j st (A.compile d s) := by
    induction d generalizing j s st with
    | zero => rw [Actor.compile,Actor.compile,move]
    | succ d ih =>
      rw [Actor.compile,Actor.compile,move]
      cases go : (A.move s).value with
      | inl => rfl
      | inr r =>
        let e := (G).call k ω st r (resulting r (w j))
        have src' : D.Sourced e.state.1.1 := by
          dsimp only [e,resulting]
          rw [(D.derived_step f k ω st r (w j)).1]
          exact (D.call_progress k ω st r _).sourced src
        have eq : B.resume s e.reply = A.resume s e.reply := agree s st k r (w j) ω src go
        apply congrArg (fun t : Transcript U ↦ t.record r e)
        change (G).execute k ω w (j+r.cost) e.state (B.compile d (B.resume s e.reply).value) = _
        rw [eq]
        exact ih _ _ _ src'
  unfold Actor.player
  rw [boot]
  exact execute l 0 _ ((G).init k ω).1 (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
