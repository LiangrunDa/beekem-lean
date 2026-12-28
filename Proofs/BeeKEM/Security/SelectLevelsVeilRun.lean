module

public import Proofs.BeeKEM.Security.SelectLevelsVeilSub

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (p : Plan U)

def cap (d : Nat) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ cap (d+1) (next (trim p d r y))

def route (d : Nat) (g : Cache U P) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (send p d r) fun y ↦
      route (d+1) (record g (send p d r) y) (next (answer p d g r y))

abbrev Player (U : Type) (P : Suite) (n : Nat) := Game.Player U (Response U P n)

def limit (A : Player U P n) : Player U P n := fun y ↦ cap p 0 (A y)

def run (A : Player U P n) : Player U P n := fun y ↦ route p 0 none (A y)

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem execute (j d : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    Aligned ((D.derived f).game.execute k ω w j st (route p d st.1.1.project a))
      ((D.derived f).game.execute k ω w j st (cap p d a)) := by
  induction a generalizing j d st with
  | stop => exact ⟨rfl,⟨fun _ _ ↦ .rfl,fun _ _ _ h ↦ h,fun _ _ h ↦ h⟩,rfl,rfl⟩
  | ask r next ih =>
    let a := (D.derived f).game.call k ω st r (resulting r (w j))
    let y := (D.derived f).game.call k ω st (send p d r) (resulting (send p d r) (w j))
    obtain ⟨state,auto,eq,sub⟩ := same D f k ω st r (w j) p d
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact (D.call_progress k ω st r _).sourced src
    rw [route,cap,Game.execute,Game.execute]
    refine Aligned.record ?_ auto sub
    change Aligned ((D.derived f).game.execute k ω w (j + (send p d r).cost) y.state
      (route p (d+1) (record st.1.1.project (send p d r) y.reply)
        (next (answer p d st.1.1.project r y.reply))))
      ((D.derived f).game.execute k ω w (j+r.cost) a.state (cap p (d+1) (next (trim p d r a.reply))))
    dsimp only [y]
    rw [state,eq,keep D f k ω st r (w j) p d src,cost]
    exact ih _ _ _ _ sourced

theorem actual (A : Player U P n) :
    Aligned ((D.derived f).game.run (run p A) k w ω) ((D.derived f).game.run (limit p A) k w ω) :=
  execute p D f k ω w 0 0 ((D.derived f).game.init k ω).1 (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)

theorem never (A : Player U P n) : NeverCompromise (run (quiet U) A) := by
  intro y
  suffices ∀ (a : Strategy U (Response U P n)) d g, NoCompromise (route (quiet U) d g a) from
    this _ _ _
  intro a
  induction a with
  | stop => exact fun _ _ ↦ trivial
  | ask r next ih =>
    intro d g
    rw [route,NoCompromise]
    refine ⟨fun x ↦ ?_,fun _ ↦ ih _ _ _⟩
    cases r <;> simp [send,quiet]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
