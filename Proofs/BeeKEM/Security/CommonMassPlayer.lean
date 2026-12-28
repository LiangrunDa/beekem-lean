module

public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable {U R T Ω : Type}

def acceptAll : Strategy U R → Strategy U R
  | .stop _ => .stop true
  | .ask r go => .ask r fun y ↦ acceptAll (go y)

def track (A : Game.Player U R) : Game.Player U R :=
  fun y ↦ acceptAll (A y)

def positive (t : Transcript U) := {t with guess := true}

theorem execute (G : Game U Ω T R) (a : Strategy U R) (k : Nat) (ω : Ω)
    (w : Nat → Bool) (j : Nat) (s : T) :
    G.execute k ω w j s (acceptAll a) = positive (G.execute k ω w j s a) := by
  induction a generalizing j s with
  | stop => rfl
  | ask r go ih =>
    rw [acceptAll, Game.execute, Game.execute]
    dsimp only
    rw [ih]
    rfl

theorem run (G : Game U Ω T R) (A : Game.Player U R) (k : Nat) (ω : Ω) (w : Nat → Bool) :
    G.run (track A) k w ω = positive (G.run A k w ω) :=
  execute G _ _ _ _ _ _

theorem within {a : Strategy U R} (bound : a.Within q) : (acceptAll a).Within q := by
  induction a generalizing q with
  | stop => trivial
  | ask r go ih =>
    cases q with
    | zero => contradiction
    | succ q => exact fun y ↦ ih y (bound y)

theorem queries {A : Game.Player U R} (limit : Game.QueryBound A q) :
    Game.QueryBound (track A) q := fun y ↦ within (limit y)

variable {use : User m → Nat → Prop}

theorem only {a : Strategy (User m) (Archive.Response (User m) P n)}
    (reads : Public.ReadsOnly use a) :
    Public.ReadsOnly use (acceptAll a) := by
  induction a with
  | stop => trivial
  | ask r go ih =>
    exact ⟨fun u c eq no z w ↦ congrArg acceptAll (reads.1 u c eq no z w),
      fun y ↦ ih y (reads.2 y)⟩

theorem reads {A : Player P n m} (read : Public.Reads use A) :
    Public.Reads use (track A) := fun y ↦ only (read y)

def tracked (A : Derived.Tagged P n m q) : Derived.Tagged P n m q :=
  fun t ↦ track (A t)

theorem visible (D : Data (User m) Ω P n) (f : Transform Ω n)
    (A : Player P n m) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    Public.visible ((D.derived f).game.run (track A) k w ω) =
      positive (Public.visible ((D.derived f).game.run A k w ω)) := by rw [run]; rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
