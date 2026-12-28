module

public import Proofs.BeeKEM.Security.SelectLevelsSummitCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable (fill : P.SK) (c : Nat)

theorem adapt_guard (d : Nat) (s : Syntax.State U) (l : List P.PK)
    (a : Strategy U (Response U P n)) :
    Collect.adapt fill c l ((guard d).guard false s a) =
      (guard d).guard false s (Collect.adapt fill c l a) := by
  induction a generalizing s l with
  | stop => rfl
  | ask r next ih =>
    rw [Collect.adapt,Live.Monitor.Policy.guard,Live.Monitor.Policy.guard]
    split
    · rw [Collect.adapt]
      congr 1
      funext y
      exact ih _ _ _
    rfl

theorem adapt_end (F : EndFilter.Test U) (v : Observe.State U) (l : List P.PK)
    (a : Strategy U (Response U P n)) :
    Collect.adapt fill c l (EndFilter.gate F v a) =
      EndFilter.gate F v (Collect.adapt fill c l a) := by
  induction a generalizing v l with
  | stop => rfl
  | ask r next ih =>
    simp only [EndFilter.gate,Collect.adapt]
    exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ _ _)

theorem commute (d : Nat) (A : Veil.Player U P n) :
    Collect.player fill c (part d A) = part d (Collect.player fill c A) := by
  funext y
  unfold Collect.player part Live.Monitor.Policy.apply EndFilter.wrap
  rw [adapt_guard,adapt_end]

theorem respects (d : Nat) {A : Veil.Player U P n} (ok : Collect.Respects c A) :
    Collect.Respects c (part d A) := by
  intro x
  rw [commute,ok x]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
