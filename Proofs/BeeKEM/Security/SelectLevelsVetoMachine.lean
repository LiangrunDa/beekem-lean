module

public import Proofs.BeeKEM.Security.SelectLevelsCollectAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

abbrev Check (U Y σ : Type) := σ → Request U → Y → Tick Bool

variable (C : Actor U Y σ) (p : Check U Y σ) (keep : Bool)

def test (s : σ) (a : Bool ⊕ Request U) (y : Y) : Tick Bool :=
  match a with
  | .inl _ => ⟨true,1⟩
  | .inr r => p s r y

def verdict (clean : Bool) : Bool ⊕ Request U → Bool ⊕ Request U
  | .inl b => .inl (b && (keep == clean))
  | .inr r => .inr r

def step (s : σ) (clean b : Bool) (y : Y) : Bool × σ :=
  if keep && !b then (false,s) else (clean && b,(C.resume s y).value)

def machine : Actor U Y (Bool × σ) where
  boot y := ⟨(true,(C.boot y).value),(C.boot y).steps+2⟩
  move t :=
    if keep && !t.1 then ⟨.inl false,3⟩ else
      ⟨verdict keep t.1 (C.move t.2).value,(C.move t.2).steps+6⟩
  resume t y :=
    let a := C.move t.2
    let b := test p t.2 a.value y
    ⟨step C keep t.2 t.1 b.value y,a.steps + b.steps + (C.resume t.2 y).steps + 12⟩

theorem running (s : σ) (clean : Bool) (on : (keep && !clean) = false) :
    ((machine C p keep).move (clean,s)).value = verdict keep clean (C.move s).value := by
  simp only [machine,on,Bool.false_eq_true,ite_false]

theorem next (s : σ) (clean : Bool) (y : Y) :
    ((machine C p keep).resume (clean,s) y).value =
      step C keep s clean (test p s (C.move s).value y).value y := rfl

theorem ended (s : σ) (j : Nat) :
    (machine C p true).compile j (false,s) = .stop false := by
  cases j <;> rw [Actor.compile] <;> rfl

theorem unchanged (s : σ) (j : Nat) :
    (machine C p false).compile j (false,s) = C.compile j s := by
  induction j generalizing s with
  | zero =>
    rw [Actor.compile,Actor.compile]
    rw [running _ _ _ _ _ rfl]
    cases (C.move s).value <;> simp [verdict,Actor.final]
  | succ j ih =>
    rw [Actor.compile,Actor.compile]
    rw [running _ _ _ _ _ rfl]
    cases (C.move s).value <;> simp [verdict,next,step,ih]

theorem ask (s : σ) (j : Nat) {r : Request U} (go : (C.move s).value = .inr r) :
    let A := machine C p keep
    A.compile (j+1) (true,s) = .ask r (fun y ↦
      A.compile j (step C keep s true (p s r y).value y)) := by
  dsimp only
  rw [Actor.compile]
  simp [running _ _ keep s true (by simp),go,next,test,verdict]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
