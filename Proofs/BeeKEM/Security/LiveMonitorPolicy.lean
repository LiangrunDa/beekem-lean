module

public import Proofs.BeeKEM.Security.LiveMonitorBound
public import Proofs.BeeKEM.Security.LiveAgreementReplay
public import Proofs.BeeKEM.Security.SelectCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Monitor

open Cost (Tick)
open IdealSecret SingleChallenge

structure Policy (U R X : Type) where
  boot : R → Tick X
  allow : X → Request U → Tick Bool
  step : X → Request U → R → Tick X

variable {U Ω X S R : Type} {P : Suite} {n : Nat}

namespace Policy

variable (F : Policy U R X) (b : Bool)

def guard (s : X) : Strategy U R → Strategy U R
  | .stop v => .stop v
  | .ask r next =>
    if (F.allow s r).value then
      .ask r (fun y ↦ guard (F.step s r y).value (next y))
    else .stop b

def apply (A : Game.Player U R) : Game.Player U R :=
  fun y ↦ F.guard b (F.boot y).value (A y)

theorem outcome (G : Game U Ω S R) (k : Nat) (x : Ω) (w : Nat → Bool)
    (j : Nat) (st : S) (s : X) (a : Strategy U R) :
    Outcome (G.execute k x w j st a)
      (fun v ↦ G.execute k x w j st (F.guard v s a)) := by
  induction a generalizing j st s with
  | stop => exact .inl fun _ ↦ rfl
  | ask r next ih =>
    let z := G.call k x st r (if r.cost = 0 then none else some (w j))
    by_cases h : (F.allow s r).value = true
    · simp only [guard,h,↓reduceIte,Game.execute]
      exact (ih z.reply (j+r.cost) z.state (F.step s r z.reply).value).record r z
    · simp only [guard,h,Bool.false_eq_true,↓reduceIte,Game.execute]
      refine .inr ⟨List.nil_prefix,?_,rfl,rfl⟩
      exact Nat.succ_pos _

theorem stops (G : Game U Ω S R) (A : Game.Player U R) (k : Nat) :
    Stops G A (fun v ↦ F.apply v A) k :=
  fun _ x ↦ F.outcome G k x _ 0 _ _ _

end Policy

variable [DecidableEq U] (D : Data U Ω P n)

theorem raw (A : Game.Player U (Controller.Reply n (Reply U P)))
    (B : Bool → Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) :
    Keeps D.controller.source.game A B k :=
  fun b x sub ↦ (Agreement.stable_of_prefix D k x (fun _ ↦ b) (B true) A sub).safe

theorem derived (f : Transform Ω n)
    (A : Game.Player U (Controller.Reply n (Reply U P)))
    (B : Bool → Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) :
    Keeps (D.derived f).game A B k :=
  fun b x sub ↦ (Agreement.stable_derived_of_prefix D f k x (fun _ ↦ b) (B true) A sub).safe

end Proofs.BeeKEM.Security.Live.Monitor
