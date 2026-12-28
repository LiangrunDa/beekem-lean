module

public import Proofs.BeeKEM.Security.LiveMultiCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

abbrev Transform (Ω : Type) (n : Nat) := Ω → Nat → Bits n → Bits n

variable {U Ω : Type} {P : Suite} {n : Nat}

namespace Public

def relay (f : Nat → Bits n → Bits n) (r : Request U) (b : Bool) (op : Nat)
    (y : Controller.Reply n (Reply U P)) : Controller.Reply n (Reply U P) :=
  match r with
  | .challenge .. => if b then y.map id (Option.map (f op)) else y
  | .reveal .. => y.map id (Option.map (f op))
  | _ => y

variable [DecidableEq U]

def redirect (I : Inputs U P) (f : Nat → Bits n → Bits n) (k : Nat) (w : Nat → Bool)
    (s : State U P) (j : Nat) :
    Strategy U (Controller.Reply n (Reply U P)) → Strategy U (Controller.Reply n (Reply U P))
  | .stop b => .stop b
  | .ask r next =>
    let a := I.plain k s r
    .ask r fun z ↦ redirect I f k w a.state (j+r.cost) (next (relay f r (w j) a.op z))

end Public

namespace Data

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)

def derived : Source U Ω (Controller.State U (State U Ω P))
    (Controller.Reply n (Reply U P)) (Bits n) where
  init := D.controller.source.init
  graph := D.controller.source.graph
  ordinary k x s r :=
    let a := D.controller.ordinary k x s r
    {a with reply := Public.relay (f x) r true a.op a.reply}
  challenge _ x s u c :=
    let a := D.controller.fetch s u c
    {a with reply := a.reply.map (f x a.op)}
  encode := D.controller.source.encode

def derivedFinal (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) : Sample U P :=
  D.controller.sample ((D.derived f).game.finalState A k w ω).1.1

def adapt (k : Nat) (x : Ω) (w : Nat → Bool) (A : Game.Player U (Controller.Reply n (Reply U P))) :
    Game.Player U (Controller.Reply n (Reply U P)) :=
  fun hello ↦ Public.redirect (D.publicInputs x) (f x) k w (none, ∅) 0 (A hello)

variable (k : Nat) (ω : Coins Ω (Bits n)) (st : Controller.State U (State U Ω P) × Nat)

theorem derived_challenge (u : U) (c : Nat) (b : Bool) :
    let a := D.controller.fetch st.1 u c
    ((D.derived f).game.call k ω st (.challenge u c) (some b)).reply =
      .inr (a.reply.map fun z ↦ if b then f ω.1 a.op z else ω.2 st.2) := by
  cases b
  · dsimp only
    let a := D.controller.fetch st.1 u c
    change Sum.inr (Option.map (fun _ ↦ ω.2 st.2) (a.reply.map (f ω.1 a.op))) = _
    rw [Option.map_map]
    rfl
  · rfl

theorem derived_reveal (u : U) (c : Nat) :
    let a := D.controller.fetch st.1 u c
    ((D.derived f).game.call k ω st (.reveal u c) none).reply =
      .inr (a.reply.map (f ω.1 a.op)) := rfl

theorem derived_step (r : Request U) (b : Bool) :
    let choice := if r.cost = 0 then none else some b
    let a := D.controller.source.game.call k ω st r choice
    let d := (D.derived f).game.call k ω st r choice
    d.state = a.state ∧ r.record d = r.record a ∧ d.autoWin = a.autoWin ∧
      d.reply = Public.relay (f ω.1) r b (D.controller.plain k ω.1 st.1 r).op a.reply := by
  cases r with
  | challenge u c =>
    cases b
    · refine ⟨rfl, rfl, rfl, ?_⟩
      exact D.derived_challenge f k ω st u c false
    · exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem projected_op (r : Request U) (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) :
    ((D.publicInputs ω.1).plain k (project st.1) r).op =
      (D.controller.plain k ω.1 st.1 r).op := by
  have eq := congrArg Answer.op (D.plain_project st.1 k r src)
  rw [seed] at eq
  exact eq

end Data
end Proofs.BeeKEM.Security.Live
