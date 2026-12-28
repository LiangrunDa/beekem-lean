module

public import Proofs.BeeKEM.Security.SelectLevelsVeilCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

open Agreement
open Veil (Cache blank record)

variable {U Ω σ : Type} {P : Suite} {n : Nat}

def lit (s : Snapshot U P) : Bool :=
  s.messages.any fun e ↦ e.msg.rotator.isSome

def strip : Request U → Response U P n → Response U P n
  | .compromise _, .inl (.snapshot s) =>
    if lit s then .inl (.snapshot s) else .inl (.snapshot {s with held := []})
  | _, y => y

def cap : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ cap (next (strip r y))

def limit (A : Veil.Player U P n) : Veil.Player U P n := fun y ↦ cap (A y)

variable [DecidableEq U]

def send (g : Cache U P) : Request U → Request U
  | .compromise x => if lit (blank g x) then .compromise x else .create x [x]
  | r => r

def answer (g : Cache U P) : Request U → Response U P n → Response U P n
  | .compromise x, y => if lit (blank g x) then y else .inl (.snapshot (blank g x))
  | _, y => y

def route (g : Cache U P) : Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (send g r) fun y ↦
      route (record g (send g r) y) (next (answer g r y))

def run (A : Veil.Player U P n) : Veil.Player U P n := fun y ↦ route none (A y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
