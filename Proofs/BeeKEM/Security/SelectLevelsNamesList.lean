module

public import Proofs.BeeKEM.Security.SelectLevelsNamesInstall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

theorem added (xs : List (Message U P)) :
    (xs.map (msg f)).filterMap Message.added = (xs.filterMap Message.added).map f := by
  rw [List.filterMap_map,List.map_filterMap]
  exact congrArg (fun g ↦ xs.filterMap g) (funext fun a ↦ by cases a <;> rfl)

theorem removed (xs : List (Message U P)) :
    (xs.map (msg f)).filterMap Message.removed = (xs.filterMap Message.removed).map f := by
  rw [List.filterMap_map,List.map_filterMap]
  exact congrArg (fun g ↦ xs.filterMap g) (funext fun a ↦ by cases a <;> rfl)

variable [DecidableEq U] [DecidableEq V]

theorem erase_dups (xs : List U) : (xs.map f).eraseDups = xs.eraseDups.map f := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have eq : (fun a ↦ !(a == f x)) ∘ f = fun b ↦ !(b == x) := by
      funext b
      apply Bool.eq_iff_iff.mpr
      simp [f.injective.eq_iff]
    rw [List.map_cons,List.eraseDups_cons,List.eraseDups_cons,List.map_cons,
      List.filter_map,eq,erase_dups]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem retain (xs ys : List U) :
    (xs.map f).filter (fun x ↦ decide (x ∉ ys.map f)) =
      (xs.filter fun x ↦ decide (x ∉ ys)).map f := by
  rw [List.filter_map]
  have eq : (fun x ↦ decide (x ∉ ys.map f)) ∘ f = fun x ↦ decide (x ∉ ys) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,decide_eq_true_eq,List.mem_map,f.injective.eq_iff]
    exact not_congr ⟨fun ⟨_,h,e⟩ ↦ e ▸ h,fun h ↦ ⟨x,h,rfl⟩⟩
  rw [eq]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
