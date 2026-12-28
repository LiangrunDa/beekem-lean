module

public import Proofs.BeeKEM.Security.SelectLevelsRedactPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat)

def extend (hello : Response U P n) (g : Veil.Cache U P) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ extend hello (Veil.record g r y)
      (next (rebuild fill k hello g r y))

def overlay (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ extend fill k y none (A y)

variable (p : Veil.Plan U) (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool)

theorem simulate (d j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    let G := (D.derived f).game
    let hello : Response U P n := .inl (.ready (D.initial st.1.1.seed))
    let left := Veil.cap p d (extend fill k hello st.1.1.project a)
    let right := adapt fill p d a
    G.execute k ω w j st left = G.execute k ω w j st right ∧
      frames G k ω w j st left = frames G k ω w j st right := by
  induction a generalizing j st d with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    have move : D.Progress st.1.1 ans.state.1.1 := by
      dsimp only [ans,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact D.call_progress k ω st r _
    have eq := one fill k p d D f ω st r (w j) src
    have record := Veil.call D f k ω st r (w j) src
    have tail := ih (deliver fill p d r ans.reply) (d+1) (j+r.cost) ans.state (move.sourced src)
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [ans,resulting] at eq record tail
    dsimp only [extend,Veil.cap,adapt,Game.execute,frames,resulting]
    rw [record_trim,record,eq,tail.1,tail.2]
    exact ⟨rfl,rfl⟩

theorem actual (A : Veil.Player U P n) :
    let G := (D.derived f).game
    G.run (Veil.limit p (overlay fill k A)) k w ω = G.run (player fill p A) k w ω ∧
      journal G k ω w (Veil.limit p (overlay fill k A)) = journal G k ω w (player fill p A) :=
  simulate fill k p D f ω w 0 0 ((D.derived f).game.init k ω).1
    (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
