module

public import Proofs.BeeKEM.Security.SelectLevelsInstantReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable (p : Rule U)

def plan : Option U → Veil.Plan U
  | none => Veil.quiet U
  | some _ => Narrow.top U 1

def send (a : Option U) := Veil.send (plan a) 0

def answer (a : Option U) (g : Veil.Cache U P) (r : Request U) (y : Response U P n) :=
  Veil.answer (plan a) 0 g r y

def route (a : Option U) (g : Veil.Cache U P) :
    Strategy U (Response U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (send a r) fun y ↦
      route (pending p r y) (Veil.record g (send a r) y) (next (answer a g r y))

variable {p} {a : Option U} {s : Strategy U (Response U P n)}

theorem exact_route (ok : Ready p a s) (g : Veil.Cache U P) :
    Exact p a (route p a g s) := by
  induction s generalizing a g with
  | stop => exact ok
  | ask r next ih =>
    rw [Ready] at ok
    rw [route,Exact]
    constructor
    · intro x
      cases a with
      | none => cases r <;> simp [send,Veil.send,plan,Veil.quiet]
      | some u =>
        obtain rfl := ok.1 u rfl
        simp [send,Veil.send,plan,Narrow.top]
    intro y
    have first : pending p (send a r) y = pending p r y := by
      cases r with
      | compromise => rw [send,Veil.send]; split <;> rfl
      | _ => rfl
    have second : pending p r (answer a g r y) = pending p r y := by cases r <;> rfl
    rw [first]
    have child := ih _ (ok.2.2 (answer a g r y)) (Veil.record g (send a r) y)
    rwa [second] at child

def wrap (fill : P.SK) (p : Rule U) (A : Veil.Player U P n) : Veil.Player U P n :=
  fun y ↦ route p none none
    (Redact.overlay fill 1 (EndFilter.wrap (Veil.test 1) A) y)

theorem exact_wrap (fill : P.SK) {A : Veil.Player U P n} (ok : Available p A)
    (y : Response U P n) : Exact p none (wrap fill p A y) :=
  exact_route (((ok y).gate (Veil.test 1) Observe.start).extend fill 1 y none) none

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
