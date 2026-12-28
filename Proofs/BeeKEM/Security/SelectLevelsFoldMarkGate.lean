module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkCause

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

variable {U Ω : Type} {p : Rule U} {a : Option U} {s : Strategy U (Response U P n)}
    {xs : List U} {lo hi j k : Nat}

variable [DecidableEq U] (F : EndFilter.Test U) (v : Observe.State U)

theorem Exact.gate (ok : Exact p a s) : Exact p a (EndFilter.gate F v s) := by
  induction s generalizing v a with
  | stop => exact ok
  | ask r next ih =>
    rw [Exact] at ok
    exact ⟨ok.1,fun y ↦ ih y _ (ok.2 y)⟩

theorem Prefix.gate (ok : Prefix p xs s) : Prefix p xs (EndFilter.gate F v s) := by
  induction xs generalizing v s with
  | nil => exact Exact.gate F v (show Exact p none s from ok)
  | cons x xs ih =>
    cases s with
    | stop => contradiction
    | ask r next =>
      rw [Prefix] at ok
      exact ⟨ok.1,fun y ↦ ih _ (ok.2 y)⟩

theorem Ordered.wrap {p : Rule (User m)} {A : Veil.Player (User m) P n}
    (ok : Ordered p A) (C : EndFilter.Test (User m)) : Ordered p (EndFilter.wrap C A) :=
  fun y ↦ Prefix.gate _ _ (ok y)

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
