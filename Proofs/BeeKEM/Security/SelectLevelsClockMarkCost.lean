module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkScan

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

def countFee (N : Nat) := addBound N + laterBound N + 6

def findFee (N : Nat) := extractBound N+N*3+1+scanBound N (countFee N+1)+2

theorem count_steps (i : Slot q) (a : Entry m) (ok : Meter.Log.Fits R N) (mem : a.1 ∈ R.leaks) :
    (count R i a).steps ≤ countFee N :=
  Nat.add_le_add_right (Nat.add_le_add (lastAdd_steps _ _ _ ok (ok.view _ mem))
    (later_steps _ _ _ _ ok (ok.view _ mem))) _

theorem find_steps (k : Nat) (i : Slot q) (len : t.log.length ≤ N) (views : ViewBound t.log N) :
    (find k i t).steps ≤ findFee N := by
  have ok := fits len views
  simp only [find,extract_value,findFee]
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact Nat.add_le_add_right
      (Nat.add_le_add (extract_steps len) (Nat.mul_le_mul_right 3 ok.leaks)) 1
  apply first_steps (by rw [List.length_zipIdx]; exact ok.leaks)
  intro a mem
  exact Nat.add_le_add_right (count_steps i a ok
    (List.mem_iff_getElem?.mpr ⟨a.2,List.mem_zipIdx_iff_getElem?.mp mem⟩)) _

theorem count_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ countFee (N z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let base := scan_poly pn ((scan_poly pn three).add (PolyBound.const 2))
  let add := ((base.add one).add ((pn.mul three).add one)).add one
  (add.add (later_poly pn)).add (PolyBound.const 6)

theorem find_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ findFee (N z)) :=
  let one := PolyBound.const 1
  ((((extract_poly pn).add (pn.mul (PolyBound.const 3))).add one).add
    (scan_poly pn ((count_poly pn).add one))).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
