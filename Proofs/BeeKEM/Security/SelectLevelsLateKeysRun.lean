module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Veil (Cache record Aligned)

abbrev Player (U : Type) (P : Suite) (n : Nat) := Veil.Player U P n

variable (p : Rule U)

def cap (v : Observe.State U) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ cap (advance p v r) (next (trim p v r y))

def route (v : Observe.State U) (g : Cache U P) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (send p v r) fun y ↦
      route (advance p v r) (record g (send p v r) y) (next (answer p v g r y))

def limit (A : Player U P n) : Player U P n := fun y ↦ cap p Observe.start (A y)

def run (A : Player U P n) : Player U P n := fun y ↦ route p Observe.start none (A y)

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem execute (j : Nat) (v : Observe.State U) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    Aligned ((D.derived f).game.execute k ω w j st (route p v st.1.1.project a))
      ((D.derived f).game.execute k ω w j st (cap p v a)) := by
  induction a generalizing j v st with
  | stop => exact ⟨rfl,⟨fun _ _ ↦ .rfl,fun _ _ _ h ↦ h,fun _ _ h ↦ h⟩,rfl,rfl⟩
  | ask r next ih =>
    let a := (D.derived f).game.call k ω st r (resulting r (w j))
    let y := (D.derived f).game.call k ω st (send p v r) (resulting (send p v r) (w j))
    obtain ⟨state,auto,eq,sub⟩ := same p v D f k ω st r (w j)
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    rw [route,cap,Game.execute,Game.execute]
    refine Aligned.record ?_ auto sub
    change Aligned ((D.derived f).game.execute k ω w (j + (send p v r).cost) y.state
      (route p (advance p v r) (record st.1.1.project (send p v r) y.reply)
        (next (answer p v st.1.1.project r y.reply))))
      ((D.derived f).game.execute k ω w (j+r.cost) a.state (cap p (advance p v r) (next (trim p v r a.reply))))
    dsimp only [y]
    rw [state,eq,keep p v D f k ω st r (w j) src,cost]
    exact ih _ _ _ _ sourced

theorem actual (A : Player U P n) :
    Aligned ((D.derived f).game.run (run p A) k w ω) ((D.derived f).game.run (limit p A) k w ω) :=
  execute p D f k ω w 0 Observe.start ((D.derived f).game.init k ω).1 (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
