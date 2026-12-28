module

public import Proofs.BeeKEM.Security.CommonPrefixDepth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Decision
open Meter.Sheet (Compatible repairMask)

variable (mark : User m → Bool)

def restrict (d : Nat) (N : Mask m q) : Mask m q :=
  ⟨mark, fun i ↦ if i.val < d then false else N.row i⟩

theorem window_fits (q d : Nat) : Fits mark d (window mark q d) :=
  ⟨rfl,fun i lt ↦ by simp [window,lt]⟩

theorem repair_eq {d : Nat} {log : List (Field m q)}
    (same : ∀ N, Compatible log N ↔ Fits mark d N) (N : Mask m q) :
    repairMask log N = restrict mark d N := by
  have good := (same _).mpr (window_fits mark q d)
  have changed := (same _).mp (good.repaired N)
  refine congrArg₂ Mask.mk changed.1 (funext fun i ↦ ?_)
  by_cases before : i.val < d
  · exact (changed.2 i before).trans (ite_eq_left before).symm
  · have no : Field.epoch i ∉ log := by
      intro hi
      have h := good _ hi
      simp [Field.allowed, window, Nat.le_of_not_gt before] at h
    simp [no, before]

variable (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (k : Nat)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool)
    (F : Opening P n m X)

local notation "G" => generate m q h hh K e

theorem report_eq (matchKey : Matches g e f) (v : Wide.Valid K x)
    (safe : CanRead mark G f x t w k F) :
    let T := decideTree (q := q) mark hh fill g k F
    T.value (tape x) = some (selected F G f x t w k) ∧
      ∀ N, Compatible (T.eval (tape x)).2 N ↔ Fits mark (depthOf G f x t w k F) N := by
  intro T
  let y := selected F G f x t w k
  have iff (N : Mask m q) :
      T.value (tape x) = some y ∧ Compatible (T.eval (tape x)).2 N ↔
        Fits mark (depthOf G f x t w k F) N := by
    exact (decide_iff mark hh fill g k K e f x t w F matchKey v N y).trans
      ((and_iff_right (show selected F G f x t w k = y from rfl)).trans
        (works_iff mark N f x t w k hh fill K e F safe))
  have hv := ((iff _).mpr (window_fits mark q _)).1
  exact ⟨hv,fun N ↦ ⟨fun a ↦ (iff N).mp ⟨hv,a⟩,fun a ↦ ((iff N).mpr a).2⟩⟩

theorem adjusted_iff (matchKey : Matches g e f) (v : Wide.Valid K x)
    (safe : CanRead mark G f x t w k F)
    (C : X → Menu m q L) (use : Access m) (u : Transcript (User m)) :
    let T := decideTree (q := q) mark hh fill g k F
    let ans := T.remember.eval (tape x)
    let i := selected F G f x t w k
    let d := depthOf G f x t w k F
    Decision.check (plan C use k) ans = true ∧ (plan C use k ans.1).ok u = true ↔
      ∃ r, ValidMask use k u (restrict mark d ((C i).mask r)) := by
  intro T ans i d
  let log := (T.eval (tape x)).2
  obtain ⟨val,same⟩ := report_eq mark hh fill g k K e f x t w F matchKey v safe
  have eq : ans = ((some i,log),log) := by
    unfold ans
    rw [Decision.remember_eval]
    exact Prod.ext (Prod.ext val rfl) rfl
  have check : Decision.check (plan C use k) ans = true := by
    rw [eq, Decision.check_iff]
    exact fun a mem r ↦ ((same _).mpr (window_fits mark q d)).repaired ((C i).mask r) a mem
  rw [and_iff_right check, eq]
  change (adjust log (C i)).chosen k use u = true ↔ _
  rw [Menu.chosen_iff]
  exact exists_congr fun r ↦ iff_of_eq (congrArg (ValidMask use k u)
    (repair_eq mark same ((C i).mask r)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
