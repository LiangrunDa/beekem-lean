module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteMinimum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

open Turns (demand mem_demand want bans)
open Online (Covers)
open Online.Adaptive.Ordinal (author author_of author_same)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {F : Fin n → Policy m q} {x : Route m n}

open Online.Adaptive.Ordinal (locate locate_value locateFee locate_steps locate_poly)
open Select.Meter.Log (Tables extract extract_value extract_steps extractBound extract_poly)
open Cost (Tick)

variable (read : ∀ a, Reader (F a)) (x : Route m n)

def row (t : Transcript (User m)) (data : Tables m) (j : Slot q) : Tick Bool :=
  let who := locate data j
  let trial := (read (x who.value)).run t
  ⟨trial.value j,who.steps+trial.steps+7⟩

def reader : Reader (mix F x) where
  run t :=
    let data := extract t.log
    let all := Cost.Path.table (row read x t data.value)
    ⟨all.value,data.steps+all.steps+(m+1)*4+4⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,row,Reader.correct,extract_value,locate_value,mix]

def fee (m q u : Nat) :=
  extractBound (q+1) + ((q+1)*(locateFee m q+u+7+3)+2) + (m+1)*4+4

theorem steps {u : Nat} (fast : ∀ a, (read a).Within u) :
    (reader read x).Within (fee m q u) := by
  intro t len views
  have fit : Select.Meter.Log.Fits (extract t.log).value (q+2) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (Nat.le_succ_of_le len)
      (fun b s leak ↦ Nat.le_succ_of_le (views b s leak))
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ ((m+1)*4)
  apply Nat.add_le_add (extract_steps len)
  apply Cost.Path.table_steps
  intro j
  exact Nat.add_le_add_right (Nat.add_le_add (locate_steps fit) (fast _ t len views)) 7

theorem fee_poly {m q u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pu : PolyBound u) : PolyBound fun z ↦ fee (m z) (q z) (u z) :=
  let n := pq.add (PolyBound.const 1)
  let cell := (((locate_poly pm pq).add pu).add (PolyBound.const 7)).add (PolyBound.const 3)
  let rows := (n.mul cell).add (PolyBound.const 2)
  let flags := (pm.add (PolyBound.const 1)).mul (PolyBound.const 4)
  (((extract_poly n).add rows).add flags).add (PolyBound.const 4)

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
