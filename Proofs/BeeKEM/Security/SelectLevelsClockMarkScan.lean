module

public import Proofs.BeeKEM.Security.SelectLevelsOneGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_steps first_value)
open Wide.Select.Meter.Log (Tables records Fits extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)

variable {N : Nat} {R : Tables m}

abbrev Entry (m : Nat) := (User m × View) × Nat

def count (R : Tables m) (i : Slot q) (a : Entry m) : Tick Nat :=
  let join := Meter.Log.lastAdd R a.1.2 a.1.1
  let num := Meter.Log.later R a.1.2 a.1.1 (max (i.val+1) join.value)
  ⟨num.value,join.steps+num.steps+6⟩

def test (R : Tables m) (k : Nat) (i : Slot q) (a : Entry m) : Tick Bool :=
  let val := count R i a
  ⟨decide (val.value < k),val.steps+1⟩

def find (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Option (Entry m)) :=
  let R := extract t.log
  let L := R.value.leaks
  let res := Wide.Select.Meter.first (test R.value k i) L.zipIdx
  ⟨res.value,R.steps+L.length*3+1+res.steps+2⟩

theorem count_value (t : Transcript (User m)) (i : Slot q) (a : Entry m) :
    (count (records t.log) i a).value = later t.log a.1.2 a.1.1 (cut t i a.1.1 a.1.2) := by
  simp only [count,Meter.Log.lastAdd_value,Meter.Log.later_value,cut]

theorem find_value (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (find k i t).value = (Scan.leaks t.log).zipIdx.find?
      (fun a ↦ decide (later t.log a.1.2 a.1.1 (cut t i a.1.1 a.1.2) < k)) := by
  simp only [find,extract_value,first_value,test,count_value]
  rfl

theorem none_iff : (find k i t).value = none ↔ Clear k (i.val+1) t.log := by
  rw [find_value,List.find?_eq_none]
  simp only [decide_eq_true_eq,not_lt,List.mem_zipIdx_iff_getElem?]
  constructor
  · intro all x s leak
    obtain ⟨r,eq⟩ := List.mem_iff_getElem?.mp (Scan.mem_leaks.mpr leak)
    exact all ((x,s),r) eq
  intro ok a eq
  exact ok a.1.1 a.1.2 (Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.2,eq⟩))

theorem found {a : Entry m} (yes : (find k i t).value = some a) :
    (Scan.leaks t.log)[a.2]? = some a.1 ∧
      later t.log a.1.2 a.1.1 (cut t i a.1.1 a.1.2) < k := by
  rw [find_value] at yes
  have hit := List.find?_some yes
  exact ⟨List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some yes),
    of_decide_eq_true hit⟩

theorem member {a : Entry m} (yes : (find k i t).value = some a) :
    Query.compromise a.1.1 a.1.2 ∈ t.log :=
  Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.2,(found yes).1⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
