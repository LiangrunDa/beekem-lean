module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysPaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack

variable {c : Nat} {s : Syntax.State U} {a : Strategy U (Response U P n)}

theorem Bound.route (ok : Bound c s a) (p : Rule U) (v : Observe.State U) (g : Veil.Cache U P) :
    Bound c s (LateKeys.route p v g a) := by
  induction a generalizing s v g with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [LateKeys.route,Bound]
    have same : (Syntax.step s (send p v r)).state = (Syntax.step s r).state := by
      rw [send]
      split
      · cases r with
        | compromise => cases s <;> rfl
        | _ => contradiction
      · rfl
    rw [same]
    refine ⟨?_,fun y ↦ ih _ (ok.2 _) _ _⟩
    rw [send]
    split
    · cases r with
      | compromise => exact fun _ _ h ↦ nomatch h
      | _ => contradiction
    exact ok.1

theorem Bound.gate (ok : Bound c s a) (F : EndFilter.Test U) (v : Observe.State U) :
    Bound c s (EndFilter.gate F v a) := by
  induction a generalizing s v with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [EndFilter.gate,Bound]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem Bound.extend (ok : Bound c s a) (fill : P.SK) (k : Nat)
    (hello : Response U P n) (g : Veil.Cache U P) :
    Bound c s (Redact.extend fill k hello g a) := by
  induction a generalizing s g with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [Redact.extend,Bound]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem Ceiling.guard {A : Player U P n} (ok : Ceiling c A)
    (fill : P.SK) (k : Nat) (p : Rule U) :
    Ceiling c (LateKeys.guard p k (Redact.overlay fill k A)) :=
  fun y ↦ (((ok y).extend fill k y none).gate (Veil.test k) Observe.start).route p Observe.start none

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
