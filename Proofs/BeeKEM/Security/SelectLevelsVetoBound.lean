module

public import Proofs.BeeKEM.Security.SelectLevelsVetoRate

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

variable {C : Actor U Y σ} {p : Check U Y σ} {r : Request U}
  {s : σ} {keep clean : Bool}

theorem live (go : ((machine C p keep).move (clean,s)).value = .inr r) :
    (keep && !clean) = false ∧ (C.move s).value = .inr r := by
  cases h : keep && !clean with
  | true => simp only [machine,h,ite_true] at go; contradiction
  | false =>
    rw [running C p keep s clean h] at go
    cases a : (C.move s).value with
    | inl => rw [a] at go; contradiction
    | inr t =>
      rw [a] at go
      exact ⟨rfl,go⟩

theorem passed (go : (C.move s).value = .inr r) (y : Y)
    (yes : (p s r y).value = true) :
    ((machine C p true).resume (true,s) y).value = (true,(C.resume s y).value) := by
  rw [next,go,test,yes]
  rfl

theorem rejected (go : (C.move s).value = .inr r) (y : Y)
    (no : (p s r y).value = false) :
    ((machine C p true).resume (true,s) y).value = (false,s) := by
  rw [next,go,test,no]
  rfl

open Wide.Select.Common.Pack
open LateKeys (Bound Ceiling)

variable [DecidableEq U] {c : Nat}

theorem bounded {t : Syntax.State U} (ok : Bound c t (C.compile j s)) (p : Check U Y σ) :
    Bound c t ((machine C p true).compile j (true,s)) := by
  induction j generalizing t s with
  | zero => trivial
  | succ j ih =>
    cases go : (C.move s).value with
    | inl b =>
      rw [Actor.compile,running _ _ _ _ _ rfl,go]
      trivial
    | inr r =>
      rw [Actor.compile,go] at ok
      dsimp only at ok
      rw [Bound] at ok
      rw [ask C p true s j go]
      rw [Bound]
      refine ⟨ok.1,?_⟩
      intro y
      cases (p s r y).value with
      | true => exact ih (ok.2 y)
      | false =>
        change Bound c _ ((machine C p true).compile j (false,s))
        rw [ended]
        trivial

theorem ceiling (ok : Ceiling c (C.player q)) (p : Check U Y σ) :
    Ceiling c ((machine C p true).player q) :=
  fun y ↦ bounded (ok y) p

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
