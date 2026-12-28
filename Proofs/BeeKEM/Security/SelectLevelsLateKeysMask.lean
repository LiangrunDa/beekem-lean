module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysScore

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

variable (fill : P.SK)

def deliver (p : Rule U) (v : Observe.State U) (r : Request U) (y : Response U P n) :=
  if hidden p v r then Redact.deliver fill (Veil.quiet U) 0 r y else y

def adapt (p : Rule U) (v : Observe.State U) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r (fun y ↦ adapt p (advance p v r) (next (deliver fill p v r y)))

def player (p : Rule U) (A : Player U P n) : Player U P n :=
  fun y ↦ adapt fill p Observe.start (A y)

theorem record_trim (p : Rule U) (d : Observe.State U) (g : Veil.Cache U P)
    (r : Request U) (y : Response U P n) :
    Veil.record g r (trim p d r y) = Veil.record g r y := by
  rw [trim]
  split
  · exact Redact.record_trim _ _ _ _ _
  · rfl

variable (k : Nat) (p : Rule U) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem one (d : Observe.State U) (st : Backend U Ω P) (r : Request U) (b : Bool)
    (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    Redact.rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project r
      (trim p d r y) = deliver fill p d r y := by
  dsimp only
  rw [trim,deliver]
  split
  · exact Redact.one fill k (Veil.quiet U) 0 D f ω st r b src
  · let full : Veil.Plan U := fun _ _ ↦ ⟨k,1⟩
    have eq := Redact.one fill k full 0 D f ω st r b src
    have big (x : U) : k ≤ (full 0 x).value := le_rfl
    dsimp only at eq
    rw [Veil.reply D f k ω st r b big,Redact.reply fill D f k ω st r b big] at eq
    exact eq

theorem simulate (d : Observe.State U) (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    let G := (D.derived f).game
    let hello : Response U P n := .inl (.ready (D.initial st.1.1.seed))
    let left := cap p d (Redact.extend fill k hello st.1.1.project a)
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
    have eq := one fill k p D f ω d st r (w j) src
    have record := Veil.call D f k ω st r (w j) src
    have tail := ih (deliver fill p d r ans.reply) (advance p d r) (j+r.cost) ans.state (move.sourced src)
    dsimp only at tail
    rw [move.seed] at tail
    dsimp only [ans,resulting] at eq record tail
    dsimp only [Redact.extend,cap,adapt,Game.execute,frames,resulting]
    rw [record_trim,record,eq,tail.1,tail.2]
    exact ⟨rfl,rfl⟩

theorem rebuilt (A : Veil.Player U P n) :
    let G := (D.derived f).game
    G.run (limit p (Redact.overlay fill k A)) k w ω = G.run (player fill p A) k w ω ∧
      journal G k ω w (limit p (Redact.overlay fill k A)) = journal G k ω w (player fill p A) :=
  simulate fill k p D f ω w Observe.start 0 ((D.derived f).game.init k ω).1
    (A ((D.derived f).game.init k ω).2) (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
