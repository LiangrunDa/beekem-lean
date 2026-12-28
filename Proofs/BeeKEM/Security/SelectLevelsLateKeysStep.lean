module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysFee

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

open Veil (Cache blank record Player Aligned)

variable (p : Rule U) (v : Observe.State U)

def hidden : Request U → Bool
  | .compromise x => !(p v x).value
  | _ => false

def send (r : Request U) :=
  if hidden p v r then Veil.send (Veil.quiet U) 0 r else r

def trim (r : Request U) (y : Response U P n) :=
  if hidden p v r then Veil.trim (Veil.quiet U) 0 r y else y

def answer (g : Cache U P) (r : Request U) (y : Response U P n) :=
  if hidden p v r then Veil.answer (Veil.quiet U) 0 g r y else y

def advance (r : Request U) := (Observe.step v (send p v r)).value

omit [DecidableEq U] in
theorem cost (r : Request U) : (send p v r).cost = r.cost := by
  unfold send
  split
  · exact Veil.cost _ _ _
  · rfl

omit [DecidableEq U] in
theorem authorized {r : Request U} {x : U} (go : send p v r = .compromise x) :
    r = .compromise x ∧ (p v x).value = true := by
  cases r with
  | compromise u =>
    cases h : (p v u).value <;> simp [send,hidden,h,Veil.send,Veil.quiet] at go
    subst u
    exact ⟨rfl,h⟩
  | _ => simp [send,hidden] at go

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem same (st : Backend U Ω P) (r : Request U) (b : Bool) :
    let G := (D.derived f).game
    let a := G.call k ω st r (resulting r b)
    let t := send p v r
    let y := G.call k ω st t (resulting t b)
    y.state = a.state ∧ y.autoWin = a.autoWin ∧
      answer p v st.1.1.project r y.reply = trim p v r a.reply ∧
      (t.record y = r.record a ∨
        ∃ x s, t.record y = .create x 0 ∧ r.record a = .compromise x s) := by
  by_cases h : hidden p v r = true
  · simp only [send,answer,trim,h,↓reduceIte]
    exact Veil.same D f k ω st r b _ _
  · simp [send,answer,trim,h]

theorem keep (st : Backend U Ω P) (r : Request U) (b : Bool) (src : D.Sourced st.1.1) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    let t := send p v r
    let y := (D.derived f).game.call k ω st t (resulting t b)
    record st.1.1.project t y.reply = a.state.1.1.project := by
  dsimp only
  rw [Veil.call D f k ω st (send p v r) b src,(same p v D f k ω st r b).1]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
