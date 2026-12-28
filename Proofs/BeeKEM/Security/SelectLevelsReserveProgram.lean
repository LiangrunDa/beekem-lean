module

public import Proofs.BeeKEM.Security.SelectLevelsReservePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}
variable {α : Type} [Policy U α]

open Collect (Bag book learn cached masked)

variable (d : α)

def probe (r : Request U) (y : Response U P n) : Option (U × P.PK) :=
  match r, y with
  | .update x, .inl (.published _ e) =>
    if skip d x e.id then none else Collect.probe 0 r y
  | _, _ => none

def advance (l : List P.PK) (r : Request U) (y : Response U P n) :=
  match probe d r y with
  | none => l
  | some (_,p) => p :: l

variable (fill : P.SK)

def adapt (l : List P.PK) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦ adapt (advance d l r y) (next (masked fill l r y))

def player (l : List P.PK) (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ adapt d fill l (A y)

def gather (l : Bag P) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop u => .stop u
  | .ask r next => .ask r fun y ↦
    let a := next (FirstKey.answer (cached fill l) r y)
    match probe d r y with
    | none => gather l a
    | some (x,_) => .ask (.compromise x) fun z ↦ gather (learn l z) a

def collect (l : Bag P) (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ gather d fill l (A y)

theorem plain {r : Request U} {y : Response U P n} {x : U} {p : P.PK}
    (ask : probe d r y = some (x,p)) : Collect.probe 0 r y = some (x,p) := by
  unfold probe at ask
  split at ask
  · split at ask
    · contradiction
    exact ask
  contradiction

variable [DecidableEq U]

theorem actual_probe {D : Data U Ω P n} {f : Transform Ω n} {ω : Coins Ω (Bits n)}
    {st : Backend U Ω P} (r : Request U) (b : Bool) (x : U) (p : P.PK) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    probe d r a.reply = some (x,p) ↔
      Collect.probe 0 r a.reply = some (x,p) ∧ ¬ skip d x a.op := by
  intro a
  by_cases ok : Collect.probe 0 r a.reply = some (x,p)
  · obtain ⟨rfl,j,e,got,_,_⟩ := Collect.trigger ok
    have post := commit_call (D := D) (st := st) (f := f) (ω := ω) (k := k) (.update x) b got
    have id : a.op = e.id := post.serial.2.1
    rw [got] at ok ⊢
    simp only [probe,id,ok,true_and]
    split <;> rename_i h <;> simp [h]
  exact iff_of_false (mt (plain d) ok) (fun both ↦ ok both.1)

theorem same_probe (v : Observe.State U) (r : Request U) (y : Response U P n) :
    probe d r (Narrow.deliver fill 0 1 v r y) = probe d r y := by
  cases r <;> rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
