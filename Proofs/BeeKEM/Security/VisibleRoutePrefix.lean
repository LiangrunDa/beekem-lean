module

public import Proofs.BeeKEM.Security.VisibleRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

open Agreement
open Veil (Cache record)

variable {m n : Nat} {P : Suite}

def index (d : Nat) (x : User m) := d * (m+1) + x.val

def send (a d : Nat) (g : Cache (User m) P) : Request (User m) → Request (User m)
  | .compromise x =>
    if index d x < a then .compromise x else VisibleRoute.send g (.compromise x)
  | r => r

def answer (a d : Nat) (g : Cache (User m) P) :
    Request (User m) → Response (User m) P n → Response (User m) P n
  | .compromise x, y =>
    if index d x < a then y else VisibleRoute.answer g (.compromise x) y
  | _, y => y

def route (a d : Nat) (g : Cache (User m) P) :
    Strategy (User m) (Response (User m) P n) → Strategy (User m) (Response (User m) P n)
  | .stop b => .stop b
  | .ask r next => .ask (send a d g r) fun y ↦
      route a (d+1) (record g (send a d g r) y) (next (answer a d g r y))

def run (a : Nat) (A : Veil.Player (User m) P n) : Veil.Player (User m) P n :=
  fun y ↦ route a 0 none (A y)

theorem start (d : Nat) (g : Cache (User m) P)
    (s : Strategy (User m) (Response (User m) P n)) :
    route 0 d g s = VisibleRoute.route g s := by
  induction s generalizing d g with
  | stop => rfl
  | ask r next ih =>
    rw [route,VisibleRoute.route]
    have one : send 0 d g r = VisibleRoute.send g r := by
      cases r <;> simp [send,VisibleRoute.send]
    have two (y : Response (User m) P n) : answer 0 d g r y = VisibleRoute.answer g r y := by
      cases r <;> simp [answer,VisibleRoute.answer]
    simp only [one,two,ih]

theorem zero (A : Veil.Player (User m) P n) : run 0 A = VisibleRoute.run A :=
  funext fun _ ↦ start 0 none _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix
