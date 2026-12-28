module

public import Proofs.BeeKEM.Security.VisibleRouteAffordable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (p : Veil.Plan U)
variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

private theorem operations (j d : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    OperationTrace.Same ((D.derived f).game.execute k ω w j st (Veil.route p d st.1.1.project a))
      ((D.derived f).game.execute k ω w j st (Veil.cap p d a)) := by
  induction a generalizing j d st with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let a := (D.derived f).game.call k ω st r (resulting r (w j))
    let y := (D.derived f).game.call k ω st (Veil.send p d r) (resulting (Veil.send p d r) (w j))
    obtain ⟨state,_,eq,sub⟩ := Veil.same D f k ω st r (w j) p d
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    rw [Veil.route,Veil.cap,Game.execute,Game.execute]
    refine OperationTrace.Same.record ?_ ?_
    · change OperationTrace.Same ((D.derived f).game.execute k ω w (j + (Veil.send p d r).cost) y.state
        (Veil.route p (d+1) (Veil.record st.1.1.project (Veil.send p d r) y.reply)
          (next (Veil.answer p d st.1.1.project r y.reply))))
        ((D.derived f).game.execute k ω w (j+r.cost) a.state (Veil.cap p (d+1) (next (Veil.trim p d r a.reply))))
      dsimp only [y]
      rw [state,eq,Veil.keep D f k ω st r (w j) p d src,Veil.cost]
      exact ih _ _ _ _ sourced
    · unfold resulting at sub
      rcases sub with h|⟨_,_,left,right⟩
      · rw [h]
      rw [left,right]
      rfl

theorem trace (A : Veil.Player U P n) :
    OperationTrace.Same ((D.derived f).game.run (Veil.run p A) k w ω) ((D.derived f).game.run (Veil.limit p A) k w ω) :=
  operations p D f k ω w 0 0 ((D.derived f).game.init k ω).1 (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
