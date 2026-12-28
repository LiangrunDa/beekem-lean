module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalKey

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
  later_steps laterBound later_poly)

def tokenFee (m q : Nat) := locateFee m q + laterBound (q+2) + 9

def fee (m q : Nat) := extractBound (q+1) + ((q+1)*(tokenFee m q+3)+2) +
    (m+1)*(q+2)*3 + 4

theorem within (f : Key m q → Signal N) : (encoder f).Within (fee m q) := by
  intro t len views
  have fit : Select.Meter.Log.Fits (extract t.log).value (q+2) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (Nat.le_succ_of_le len)
      (fun x s leak ↦ Nat.le_succ_of_le (views x s leak))
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ ((m+1)*(q+2)*3)
  apply Nat.add_le_add (extract_steps len)
  apply Cost.Path.table_steps
  intro j
  exact Nat.add_le_add_right (Nat.add_le_add (locate_steps fit)
    (later_steps _ _ _ _ fit (view_bound t j))) 9

theorem fee_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound fun z ↦ fee (m z) (q z) :=
  let a := pq.add (PolyBound.const 1)
  let b := pq.add (PolyBound.const 2)
  let w := ((locate_poly pm pq).add (later_poly b)).add (PolyBound.const 9)
  let v := (a.mul (w.add (PolyBound.const 3))).add (PolyBound.const 2)
  let s := ((pm.add (PolyBound.const 1)).mul b).mul (PolyBound.const 3)
  (((extract_poly a).add v).add s).add (PolyBound.const 4)

def alphabet (m q : Nat) := (m+1)*(q+2)

def number (u : Key m q) : User (alphabet m q) := (finProdFinEquiv u).castSucc

theorem number_inj : Function.Injective (number (m := m) (q := q)) := by
  intro x y same
  have eq := congrArg Fin.val same
  exact finProdFinEquiv.injective (Fin.ext eq)

def named (m q : Nat) := encoder (m := m) (q := q) (fun u ↦ (number u,false))

theorem named_label (t : Transcript (User m)) (c : Coord m q) :
    (named m q).label t c = (number (key t c),false) := by
  rw [named,label]

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
