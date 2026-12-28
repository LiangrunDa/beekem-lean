module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

def skip (m : Nat) : Request (User m) := .create 0 [0]

def idleSteps (a : Strategy (User m) R) : Nat → Strategy (User m) R
  | 0 => a
  | k+1 => .ask (skip m) fun _ ↦ idleSteps a k

def pad : Nat → Strategy (User m) R → Strategy (User m) R
  | _,.stop b => .stop b
  | k,.ask r next =>
    if r.cost = 1 then idleSteps (.ask r next) k
    else .ask r (fun y ↦ pad (k-1) (next y))

theorem challenge (yes : r.cost = 1) : ∃ x c, r = .challenge x c := by
  cases r <;> first | contradiction | exact ⟨_,_,rfl⟩

theorem zero (a : Strategy (User m) R) : pad 0 a = a := by
  induction a with
  | stop => rfl
  | ask r next ih =>
    rw [pad]
    split
    · rfl
    exact congrArg (Strategy.ask r) (funext ih)

theorem idle_bound (within : a.Within d) (len : k+d ≤ u) :
    (idleSteps a k).Within u := by
  induction k generalizing u with
  | zero => exact within.mono (by omega)
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u => exact fun _ ↦ ih (by omega)

theorem fits (ok : Room i j w a) (within : a.Within d) (len : j+d = q+1) :
    (pad (i.2.2.2.val-j) a).Within d := by
  induction a generalizing j w d with
  | stop => trivial
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Room] at ok
      rw [pad]
      split
      · rename_i yes
        obtain ⟨x,c,eq⟩ := challenge yes
        obtain ⟨le,after⟩ := ok.2.1 x c eq
        exact idle_bound (d := q-i.2.2.2.val+1) (fun y ↦ (after y).1)
          (by have := i.2.2.2.isLt; omega)
      intro y
      rw [Nat.sub_sub]
      exact ih y (ok.2.2 y) (within y) (by omega)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
