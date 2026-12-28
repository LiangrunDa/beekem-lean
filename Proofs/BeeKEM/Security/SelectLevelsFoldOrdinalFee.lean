module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalChart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly
  rotated_steps later_steps laterBound later_poly)

theorem view_bound (t : Transcript (User m)) (j : Slot q) :
    (t.dag.atEvent (j.val+1)).card ≤ q+2 := by
  have sub : t.dag.atEvent (j.val+1) ⊆ range (q+2) :=
    fun _ mem ↦ mem_range.mpr (Nat.lt_succ_of_le ((Cone.le_event mem).trans j.isLt))
  exact (card_le_card sub).trans (card_range _).le

namespace Chart

variable (D : Chart m q)

def cellFee (q : Nat) := Cost.scanBound (q+2) 3 + laterBound (q+2) + 9

def rowFee (m q : Nat) := extractBound (q+1) + Cost.scanBound (m+1) (cellFee q) + 4

def fee (m q : Nat) := (q+1)*(rowFee m q + 3) + 2

theorem row_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (D.row t j).steps ≤ rowFee m q := by
  have fit : Select.Meter.Log.Fits (extract t.log).value (q+2) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (Nat.le_succ_of_le len)
      (fun x s leak ↦ Nat.le_succ_of_le (views x s leak))
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (extract_steps len)
  apply Cost.someOf_steps (List.length_finRange.le)
  intro x _
  exact Nat.add_le_add_right (Nat.add_le_add (rotated_steps _ _ _ fit)
    (later_steps _ _ _ _ fit (view_bound t j))) 9

theorem steps : D.reader.Within (fee m q) :=
  fun _ len views ↦ Cost.Path.table_steps (fun _ ↦ D.row_steps len views)

theorem fee_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound fun z ↦ fee (m z) (q z) :=
  let u := pq.add (PolyBound.const 2)
  let v := pq.add (PolyBound.const 1)
  let a := ((Cost.scan_poly u (PolyBound.const 3)).add (later_poly u)).add (PolyBound.const 9)
  let b := ((extract_poly v).add (Cost.scan_poly (pm.add (PolyBound.const 1)) a)).add
    (PolyBound.const 4)
  (v.mul (b.add (PolyBound.const 3))).add (PolyBound.const 2)

end Chart

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
