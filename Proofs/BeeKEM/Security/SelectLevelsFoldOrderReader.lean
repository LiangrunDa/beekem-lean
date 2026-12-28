module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same)
open TracePlan (required)

variable {p : Rule (User m)} {t : Transcript (User m)} {M : Mask m q}
    {hh : 0 < h} {b : User m} {i j : Slot q} {e : Nat}

namespace Keep

open Cost (Tick)
open Online.Adaptive.Ordinal (locate locateFee locate_value locate_steps locate_poly)
open Select.Meter.Log (Tables records extract extract_value extract_steps extractBound extract_poly)

def cell (p : Rule (User m)) (data : Tables m) (j : Slot q) : Tick Bool :=
  let who := locate data j
  ⟨p who.value (j.val+1),who.steps+8⟩

def reader (p : Rule (User m)) (q : Nat) : Reader (keep p q) where
  run t :=
    let data := extract t.log
    let rows := Cost.Path.table (cell p data.value (q := q))
    ⟨rows.value,data.steps+rows.steps+4⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,cell,extract_value,locate_value,keep]

def fee (m q : Nat) :=
  extractBound (q+1)+((q+1)*(locateFee m q+8+3)+2)+4

theorem within (p : Rule (User m)) (q : Nat) : (reader p q).Within (fee m q) := by
  intro t len views
  have fit : Select.Meter.Log.Fits (extract t.log).value (q+2) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (Nat.le_succ_of_le len)
      (fun x s leak ↦ Nat.le_succ_of_le (views x s leak))
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add (extract_steps len)
  apply Cost.Path.table_steps
  intro j
  exact Nat.add_le_add_right (locate_steps fit) 8

theorem fee_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound fun z ↦ fee (m z) (q z) :=
  let n := pq.add (PolyBound.const 1)
  let row := ((locate_poly pm pq).add (PolyBound.const 8)).add (PolyBound.const 3)
  ((extract_poly n).add ((n.mul row).add (PolyBound.const 2))).add (PolyBound.const 4)

end Keep

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
