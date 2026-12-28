module

public import Proofs.BeeKEM.Security.Observable
public import Proofs.BeeKEM.Security.QueryBudget

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U Ω T R K V : Type} {q : Nat}

namespace Tag

abbrev Reply (V R : Type) := Option V × R

def up : Strategy U R → Strategy U (Reply V R)
  | .stop b => .stop b
  | .ask req next => .ask req fun y ↦ up (next y.2)

def down : Strategy U (Reply V R) → Strategy U R
  | .stop b => .stop b
  | .ask req next => .ask req fun y ↦ down (next (none, y))

def compile (A : V → Game.Player U R) : Game.Player U (Reply V R)
  | (some v, y) => up (A v y)
  | (none, _) => .stop false

def specialize (B : Game.Player U (Reply V R)) (v : V) : Game.Player U R :=
  fun y ↦ down (B (some v, y))

theorem down_up (V : Type) (a : Strategy U R) : down (up (V := V) a) = a := by
  induction a with
  | stop => rfl
  | ask req next ih =>
    rw [up, down]
    exact congrArg (Strategy.ask req) (funext ih)

theorem specialize_compile (A : V → Game.Player U R) : specialize (compile A) = A :=
  funext fun _ ↦ funext fun _ ↦ down_up V _

theorem down_bound {a : Strategy U (Reply V R)} (h : a.Within q) : (down a).Within q := by
  induction a generalizing q with
  | stop => trivial
  | ask req next ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun y ↦ ih (none, y) (h _)

theorem up_bound (V : Type) {a : Strategy U R} (h : a.Within q) :
    (up (V := V) a).Within q := by
  induction a generalizing q with
  | stop => trivial
  | ask req next ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun y ↦ ih y.2 (h _)

theorem specialize_queries {B : Game.Player U (Reply V R)} (h : Game.QueryBound B q)
    (v : V) : Game.QueryBound (specialize B v) q := fun _ ↦ down_bound (h _)

theorem compile_queries {A : V → Game.Player U R} :
    Game.QueryBound (compile A) q ↔ ∀ v, Game.QueryBound (A v) q := by
  constructor
  · intro h v
    simpa only [specialize_compile] using specialize_queries h v
  · rintro h ⟨_ | v, y⟩
    · exact True.intro
    · exact up_bound _ (h v y)

end Tag

namespace SingleChallenge.Source

variable (D : Source U Ω T R K) (tag : Ω → V)

def tagged : Source U Ω T (Tag.Reply V R) K where
  init k x :=
    let start := D.init k x
    (start.1, some (tag x), start.2)
  graph := D.graph
  ordinary k x s r :=
    let a := D.ordinary k x s r
    {a with reply := (none, a.reply)}
  challenge := D.challenge
  encode z := (none, D.encode z)

variable (k : Nat) (ω : Coins Ω K) (w : Nat → Bool) (j : Nat) (s : T × Nat)

theorem tagged_step (r : Request U) (bit : Option Bool) :
    let a := D.game.call k ω s r bit
    let d := (D.tagged tag).game.call k ω s r bit
    d.state = a.state ∧ r.record d = r.record a ∧ d.autoWin = a.autoWin ∧
      d.reply = (none, a.reply) := by
  cases r <;> rcases bit with _ | (_ | _) <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem tagged_execute (a : Strategy U (Tag.Reply V R)) :
    (D.tagged tag).game.execute k ω w j s a = D.game.execute k ω w j s (Tag.down a) ∧
    (D.tagged tag).game.finish k ω w j s a = D.game.finish k ω w j s (Tag.down a) := by
  induction a generalizing j s with
  | stop => exact ⟨rfl, rfl⟩
  | ask r next ih =>
    let bit := if r.cost = 0 then none else some (w j)
    let a := D.game.call k ω s r bit
    obtain ⟨st, record, auto, reply⟩ := D.tagged_step tag k ω s r bit
    obtain ⟨trace, last⟩ := ih (none, a.reply) (j+r.cost) a.state
    dsimp only [Tag.down, Game.execute, Game.finish, Transcript.record]
    rw [st, record, auto, reply, trace, last]
    exact ⟨rfl, rfl⟩

theorem tagged_run (B : Game.Player U (Tag.Reply V R)) :
    (D.tagged tag).game.run B k w ω = D.game.run (Tag.specialize B (tag ω.1)) k w ω :=
  (D.tagged_execute tag k ω w 0 (D.game.init k ω).1 (B (some (tag ω.1), (D.game.init k ω).2))).1

theorem tagged_state (B : Game.Player U (Tag.Reply V R)) :
    (D.tagged tag).game.finalState B k w ω = D.game.finalState (Tag.specialize B (tag ω.1)) k w ω :=
  (D.tagged_execute tag k ω w 0 (D.game.init k ω).1 (B (some (tag ω.1), (D.game.init k ω).2))).2

theorem compiled_run (A : V → Game.Player U R) :
    (D.tagged tag).game.run (Tag.compile A) k w ω = D.game.run (A (tag ω.1)) k w ω := by
  rw [D.tagged_run, Tag.specialize_compile]

theorem compiled_state (A : V → Game.Player U R) :
    (D.tagged tag).game.finalState (Tag.compile A) k w ω = D.game.finalState (A (tag ω.1)) k w ω := by
  rw [D.tagged_state, Tag.specialize_compile]

end SingleChallenge.Source
end Proofs.BeeKEM.Security
