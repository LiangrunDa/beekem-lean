module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same Chart same_slot)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {M : Mask m q} {C : Script m q R}

open Online.Adaptive.Ordinal (locate locate_value locateFee locate_steps locate_poly)
open Select.Meter.Log (Tables extract extract_value extract_steps extractBound extract_poly)
open Cost (Tick)

variable {yes base : Policy m q} {u v : Nat}

def emit (flag : User m → Bool) (p f : Online.Adaptive.Rows q) (data : Tables m) (j : Slot q) : Tick Bool :=
  let who := locate data j
  ⟨if flag who.value then p j else f j,who.steps+8⟩

def reader (flag : User m → Bool) (p : Reader yes) (f : Reader base) :
    Reader (blend flag yes base) where
  run t :=
    let y := p.run t
    let x := f.run t
    let data := extract t.log
    let rows := Cost.Path.table (emit flag y.value x.value data.value)
    ⟨rows.value,y.steps+x.steps+data.steps+rows.steps+(m+1)*4+6⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,emit,p.correct,f.correct,extract_value,locate_value,blend]

def fee (m q u v : Nat) :=
  u+v+extractBound (q+1)+((q+1)*(locateFee m q+8+3)+2)+(m+1)*4+6

theorem steps (flag : User m → Bool) {p : Reader yes} {f : Reader base}
    (left : p.Within u) (right : f.Within v) : (reader flag p f).Within (fee m q u v) := by
  intro t len views
  have fit : Select.Meter.Log.Fits (extract t.log).value (q+2) := by
    rw [extract_value]
    exact Select.Meter.Log.fits (Nat.le_succ_of_le len)
      (fun x s leak ↦ Nat.le_succ_of_le (views x s leak))
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add_right _ ((m+1)*4)
  apply Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (left t len views) (right t len views)) (extract_steps len))
  apply Cost.Path.table_steps
  intro j
  exact Nat.add_le_add_right (locate_steps fit) 8

theorem fee_poly {m q u v : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ fee (m z) (q z) (u z) (v z)) :=
  let n := pq.add (PolyBound.const 1)
  let cell := ((locate_poly pm pq).add (PolyBound.const 8)).add (PolyBound.const 3)
  let rows := (n.mul cell).add (PolyBound.const 2)
  let flags := (pm.add (PolyBound.const 1)).mul (PolyBound.const 4)
  ((((pu.add pv).add (extract_poly n)).add rows).add flags).add (PolyBound.const 6)

noncomputable def patch (C : Script m q R) (f : Reader base) : Reader (replace C base) :=
  reader (fun b ↦ decide (enabled C b)) (chart q (denies (unpack C))).reader f

theorem patch_steps (C : Script m q R) {f : Reader base} (right : f.Within v) :
    (patch C f).Within (fee m q (Chart.fee m q) v) :=
  steps _ (chart q (denies (unpack C))).steps right

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
