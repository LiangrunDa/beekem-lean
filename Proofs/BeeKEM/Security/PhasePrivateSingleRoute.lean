module

public import Proofs.BeeKEM.Security.PhasePrivateSingleWin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {U R X I : Type}

structure Plan (U R X I : Type) where
  boot : R → Tick X
  step : X → Request U → R → Tick X
  key : X → Request U → Tick I

namespace Plan

variable (F : Plan U R X I) [DecidableEq I] (i : I)

def admit (x : X) (r : Request U) : Tick Bool :=
  if r.cost = 0 then ⟨true,2⟩
  else let v := F.key x r
       ⟨decide (v.value = i),v.steps+3⟩

def policy : Live.Monitor.Policy U R X := ⟨F.boot,F.admit i,F.step⟩

def trim (A : Game.Player U R) : Game.Player U R := (F.policy i).apply false A

def Kept (x : X) : Strategy U R → Prop
  | .stop _ => True
  | .ask r next => (r.cost = 0 ∨ (F.key x r).value = i) ∧
      ∀ y, Kept (F.step x r y).value (next y)

def Locked (A : Game.Player U R) := ∀ y, F.Kept i (F.boot y).value (A y)

omit [DecidableEq I] in
theorem cut_kept {x : X} {a b : Strategy U R} (cut : Cut a b)
    (ok : F.Kept i x a) : F.Kept i x b := by
  induction cut generalizing x with
  | stop => trivial
  | ask _ ih =>
    rw [Kept] at ok ⊢
    exact ⟨ok.1,fun y ↦ ih y (ok.2 y)⟩

theorem admit_eq (x : X) (r : Request U) :
    ((F.policy i).allow x r).value = true ↔ r.cost = 0 ∨ (F.key x r).value = i := by
  by_cases free : r.cost = 0 <;> simp [policy,admit,free]

theorem trimmed (x : X) (a : Strategy U R) :
    Cut a ((F.policy i).guard false x a) ∧ F.Kept i x ((F.policy i).guard false x a) := by
  induction a generalizing x with
  | stop => exact ⟨.stop _ _,trivial⟩
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    next yes =>
      exact ⟨.ask fun y ↦ (ih y _).1,(F.admit_eq i x r).mp yes,fun y ↦ (ih y _).2⟩
    next => exact ⟨.stop _ _,trivial⟩

theorem locked (A : Game.Player U R) : F.Locked i (F.trim i A) :=
  fun y ↦ (F.trimmed i _ (A y)).2

theorem once {A : Game.Player U R} (one : Once A) : Once (F.trim i A) :=
  fun y ↦ (F.trimmed i _ _).1.within (one y)

theorem idle (x : X) (a : Strategy U R) (ok : Single.Within a 0) :
    (F.policy i).guard false x a = a := by
  induction a generalizing x with
  | stop => rfl
  | ask r next ih =>
    rw [Single.Within,Nat.zero_sub] at ok
    rw [Live.Monitor.Policy.guard,ite_eq_left ((F.admit_eq i _ _).mpr
      (.inl (Nat.eq_zero_of_le_zero ok.1)))]
    exact congrArg (Strategy.ask r) (funext fun y ↦ ih y _ (ok.2 y))

theorem pass (x : X) (r : Request U) (next : R → Strategy U R) (ask : r.cost ≠ 0)
    (one : Single.Within (.ask r next) 1) :
    (F.policy i).guard false x (.ask r next) =
      if (F.key x r).value = i then .ask r next else .stop false := by
  rw [Live.Monitor.Policy.guard]
  simp only [F.admit_eq,ask,false_or]
  split
  · rw [Single.Within] at one
    have eq : 1-r.cost = 0 := by omega
    rw [eq] at one
    exact congrArg (Strategy.ask r) (funext fun y ↦ F.idle i _ _ (one.2 y))
  · rfl

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
