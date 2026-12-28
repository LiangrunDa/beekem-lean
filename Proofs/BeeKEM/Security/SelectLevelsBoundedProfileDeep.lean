module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileRestrict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains required Feasible)
open Neighborhood (Coord value)

variable {E : Evidence m q h} {B M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h} {x : User m} {a : Coord m q}

open TracePlan (full_of_valid least_required required_valid required_deep required_cap)

theorem deep_iff (hh : 0 < h) :
    (restrict (Evidence.byLog q h k t) B).optimal.keep i = h ↔
      (Evidence.byLog q h k t).optimal.keep i = h ∧ Contains B (required hh i t) := by
  constructor
  · intro full
    obtain ⟨ok,box⟩ := (valid_iff (E := Evidence.byLog q h k t) (B := B)).mp
      (Evidence.optimal_valid _)
    have sub := TracePlan.least_required hh ok full.ge
    exact ⟨full_of_valid ok full.ge,fun x on ↦ box.1 x (sub.1 x on),
      fun j ↦ (sub.2 j).trans (box.2 j)⟩
  rintro ⟨full,box⟩
  obtain ⟨ready,free⟩ := (TracePlan.full_iff hh).mp full
  exact full_of_valid (valid_iff.mpr ⟨TracePlan.transfer (required_valid hh ready) free,box⟩)
    (required_deep hh i t).ge

def exceptInit (q h : Nat) (x : User m) : Profile m q :=
  ⟨fun y ↦ decide (y ≠ x),fun _ ↦ h⟩

def exceptRow (m h : Nat) (j : Slot q) (d : Nat) : Profile m q :=
  ⟨fun _ ↦ true,fun l ↦ if l = j then d else h⟩

theorem cap_init (hh : 0 < h) :
    Contains (exceptInit q h x) (required hh i t) ↔ (required hh i t).initial x = false := by
  constructor
  · intro sub
    exact Bool.eq_false_iff.mpr fun on ↦ (of_decide_eq_true (sub.1 x on)) rfl
  intro off
  refine ⟨fun y on ↦ decide_eq_true ?_,required_cap hh i t⟩
  rintro rfl
  exact Bool.noConfusion (on.symm.trans off)

theorem cap_row (hh : 0 < h) :
    Contains (exceptRow m h j d) (required hh i t) ↔ (required hh i t).keep j ≤ d := by
  constructor
  · intro sub
    simpa only [exceptRow,ite_true] using sub.2 j
  intro le
  refine ⟨fun _ _ ↦ rfl,fun l ↦ ?_⟩
  by_cases eq : l = j
  · subst l
    simpa only [exceptRow,ite_true] using le
  simpa only [exceptRow,ite_eq_right eq] using required_cap hh i t l

def without (h : Nat) : Coord m q → Profile m q
  | .inl x => exceptInit q h x
  | .inr j => exceptRow m h j 0

theorem without_iff (hh : 0 < h) :
    Contains (without h a) (required hh i t) ↔ value (required hh i t).leaves a = false := by
  cases a with
  | inl x => exact cap_init hh
  | inr j =>
    rw [without,cap_row]
    simp only [value,Sum.elim_inr,Profile.leaves,decide_eq_false_iff_not,not_lt]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
