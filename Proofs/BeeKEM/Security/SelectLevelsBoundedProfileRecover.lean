module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileAsk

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

open Grow (Reads)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)
variable {F : Grow.Checks m q}

def init (F : Grow.Checks m q) (h : Nat) (i : Slot q) (x : User m) : Tick Bool :=
  let pass := ask F h i (exceptInit q h x)
  ⟨!pass.value,pass.steps + (m+q+8)⟩

def row (F : Grow.Checks m q) (h : Nat) (i j : Slot q) : Nat → Tick Bool
  | 0 => ⟨true,1⟩
  | d+1 =>
    let pass := ask F h i (exceptRow m h j d)
    ⟨!pass.value,pass.steps + (m+q+8)⟩

def recover (F : Grow.Checks m q) (h : Nat) (i : Slot q) : Tick (Profile m q) :=
  let ini := Cost.Path.table (init F h i)
  let rows := Cost.Path.table fun j ↦ Grow.best (row F h i j) h
  ⟨⟨ini.value,rows.value⟩,ini.steps + rows.steps + 1⟩

variable (hh : 0 < h) (ok : Reads (Evidence.byLog q h k t) F)
    (good : (Evidence.byLog q h k t).optimal.keep i = h)
include ok good

theorem init_value (x : User m) :
    (init F h i x).value = (required hh i t).initial x := by
  apply Bool.eq_iff_iff.mpr
  simp only [init,Bool.not_eq_true',← Bool.not_eq_true,ask_log hh ok,good,true_and,cap_init,
    not_not]

theorem row_iff (j : Slot q) (d : Nat) :
    (row F h i j d).value = true ↔ d ≤ (required hh i t).keep j := by
  cases d with
  | zero => simp [row]
  | succ d =>
    change (!(ask F h i (exceptRow m h j d)).value) = true ↔ _
    rw [Bool.not_eq_true',← Bool.not_eq_true,ask_log hh ok,cap_row,and_iff_right good,not_le]
    rfl

theorem best_value (j : Slot q) :
    (Grow.best (row F h i j) h).value = (required hh i t).keep j := by
  have best := Grow.best_spec (row F h i j) rfl h
  have on := row_iff hh ok good j
  exact le_antisymm ((on _).mp best.2.1)
    (best.2.2 _ (TracePlan.required_cap hh i t j) ((on _).mpr le_rfl))

theorem recover_value :
    (recover F h i).value = required hh i t := by
  have ini := funext (init_value hh ok good)
  have rows := funext (best_value hh ok good)
  simp only [recover,Cost.Path.table_value]
  rw [ini,rows]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
