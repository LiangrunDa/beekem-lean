module

public import Proofs.BeeKEM.Security.PhaseCostWindow
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q d : Nat}
    (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem ordinary_cap {s : Controller.State U (State U Ω P)} (room : s.1.rank ≤ q)
    (r : Request U) :
    D.controller.ordinary k ω.1 s r = D.controller.ordinary (cap q k) ω.1 s r := by
  cases r with
  | reveal => rfl
  | _ => simp only [Controller.ordinary,Data.controller,transition_cap D k room]

theorem call_cap {s : Controller.State U (State U Ω P) × Nat} (room : s.1.1.rank ≤ q)
    (r : Request U) (v : Option Bool) :
    (D.derived f).game.call k ω s r v = (D.derived f).game.call (cap q k) ω s r v := by
  cases r with
  | challenge => rfl
  | _ => simp only [Source.game,Source.offer,Source.prepare,Data.derived,
      ordinary_cap D k ω (s := s.1) room]

theorem call_growth (s : Controller.State U (State U Ω P) × Nat)
    (r : Request U) (v : Option Bool) :
    ((D.derived f).game.call k ω s r v).state.1.1.rank ≤ s.1.1.rank+1 := by
  cases r with
  | challenge | reveal => rcases v with _ | (_ | _) <;> exact Nat.le_succ _
  | compromise x =>
    rcases v with _ | (_ | _) <;> exact (D.transition k s.1.1 (.compromise x)).growth
  | _ => rcases v with _ | (_ | _) <;> exact (D.transition k s.1.1 _).growth

variable (w : Nat → Bool)

theorem execute_cap (j : Nat) {s : Controller.State U (State U Ω P) × Nat}
    {a : Play U P n} (limit : a.Within d) (room : s.1.1.rank + d ≤ q+1) :
    let G := (D.derived f).game
    G.execute k ω w j s a = G.execute (cap q k) ω w j s a ∧
    G.finish k ω w j s a = G.finish (cap q k) ω w j s a := by
  induction a generalizing j s d with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      let v := if r.cost = 0 then none else some (w j)
      let ans := (D.derived f).game.call k ω s r v
      have step : ans.state.1.1.rank ≤ s.1.1.rank+1 := call_growth D f k ω s r v
      have same := call_cap D f k ω (s := s) (q := q) (by omega) r v
      obtain ⟨trace,final⟩ := ih ans.reply (j+r.cost) (s := ans.state) (limit _) (by omega)
      dsimp only [Game.execute,Game.finish]
      rw [← same,trace,final]
      exact ⟨rfl,rfl⟩

variable {A : Player U P n}

theorem run_cap (limit : Game.QueryBound A q) :
    (D.derived f).game.run A k w ω = (D.derived f).game.run A (cap q k) w ω :=
  (execute_cap D f k ω w 0 (s := ((D.derived f).game.init k ω).1)
    (limit ((D.derived f).game.init k ω).2) (by change 1+q ≤ q+1; omega)).1

theorem final_cap (limit : Game.QueryBound A q) :
    (D.derived f).game.finalState A k w ω = (D.derived f).game.finalState A (cap q k) w ω :=
  (execute_cap D f k ω w 0 (s := ((D.derived f).game.init k ω).1)
    (limit ((D.derived f).game.init k ω).2) (by change 1+q ≤ q+1; omega)).2

theorem run_original_cap (limit : Game.QueryBound A q) :
    D.controller.source.game.run A k w ω = D.controller.source.game.run A (cap q k) w ω := by
  rw [← D.original]
  exact run_cap _ _ _ _ _ limit

theorem final_original_cap (limit : Game.QueryBound A q) :
    D.controller.source.game.finalState A k w ω =
      D.controller.source.game.finalState A (cap q k) w ω := by
  rw [← D.original]
  exact final_cap _ _ _ _ _ limit

end Proofs.BeeKEM.Security.Live.Phase
