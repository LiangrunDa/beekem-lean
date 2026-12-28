module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack

variable {Y : Type} {i : Target.Choice m q}

theorem bounded {v : Target.ViewState (User m)} {a : Strategy (User m) Y}
    (ok : Target.Fixed i j v a) : LateKeys.Bound (i.2.2.1.val+1) v.1 a := by
  induction a generalizing j v with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [LateKeys.Bound]
    refine ⟨?_,fun y ↦ ih y (ok.2 y)⟩
    rintro x k rfl
    exact (ok.1 x k rfl).2.2.2.1.le

theorem ceiling {A : Game.Player (User m) Y} (ok : Target.Before i A) :
    LateKeys.Ceiling (i.2.2.1.val+1) A :=
  fun y ↦ bounded (ok y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
