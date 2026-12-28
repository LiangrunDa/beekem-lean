module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Instant (pending)

section
variable (p : Instant.Rule U)

def restore : Strategy U (Packet U P n) → Strategy U (Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask (clean r) fun y ↦
    match pending p (clean r) y with
    | none => restore (next (y,[]))
    | some x => .ask (.compromise x) fun z ↦ restore (next (y,Collect.learn [] z))

def body (A : Player U P n) (l : Bag P) : Veil.Player U P n :=
  fun y ↦ restore p (A (y,l.reverse))

theorem forced (s : Strategy U (Packet U P n)) : Instant.Exact p none (restore p s) := by
  induction s with
  | stop => rfl
  | ask r next ih =>
    rw [restore,Instant.Exact]
    refine ⟨fun x ↦ iff_of_false (ordinary r x) (fun h ↦ nomatch h),fun y ↦ ?_⟩
    cases pending p (clean r) y with
    | none => exact ih _
    | some x =>
      rw [Instant.Exact]
      exact ⟨fun t ↦ by simp,fun z ↦ ih _⟩

theorem within_restore {s : Strategy U (Packet U P n)} (bound : s.Within q) :
    Advance.Within q (restore p s) := by
  induction s generalizing q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      have le : Advance.charge (clean r) ≤ 1 := by cases clean r <;> simp [Advance.charge]
      have room : q ≤ q+1 - Advance.charge (clean r) := by omega
      rw [restore,Advance.Within]
      refine ⟨by omega, fun y ↦ ?_⟩
      cases pending p (clean r) y with
      | none => exact ih _ ((bound _).mono room)
      | some x =>
        rw [Advance.Within]
        exact ⟨Nat.zero_le _,fun z ↦ ih _ ((bound _).mono room)⟩

end

variable (p : Instant.Rule (User m)) (A : Player (User m) P n)

def replay : Veil.Player (User m) P n :=
  Reserve.preload (Reserve.ids m) (body p A)

theorem strict : Instant.Strict p (replay p A) :=
  ⟨body p A,rfl,fun _ _ ↦ forced p _⟩

theorem start_limit {next : Bag P → Strategy U (Response U P n)}
    (ok : ∀ l, Advance.Within q (next l)) (xs : List U) (l : Bag P) :
    Advance.Within q (Reserve.start next xs l) := by
  induction xs generalizing l with
  | nil => exact ok _
  | cons x xs ih => exact ⟨Nat.zero_le _,fun y ↦ ih (Collect.learn l y)⟩

theorem limit (bound : Game.QueryBound A q) : Advance.Limit (replay p A) q :=
  fun y ↦ start_limit (next := fun l ↦ body p A l y) (fun l ↦ within_restore p (bound (y,l.reverse))) _ []

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
