module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalAuthor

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

open Select.Meter.Log (records extract extract_value later later_value)

abbrev Key (m q : Nat) := User m × Fin (q+2)

def key (t : Transcript (User m)) : Coord m q → Key m q
  | .inl b => (b,0)
  | .inr j => (author t j,index q (count t j (author t j)))

theorem key_of (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    key t (Sum.inr j) = (b,index q (atSlot t j b)) := by
  rw [key,author_of run rot,actual run (show IsUpdate t.log (j.val+1) from ⟨b,rot⟩)]

theorem key_same (eq : Joint (j.val+1) t r) :
    key t (.inr j) = key r (.inr j) := by
  rw [key,key,author_same eq,same eq]

variable (f : Key m q → Signal N)

def token (R : Select.Meter.Log.Tables m) (t : Transcript (User m)) (j : Slot q) : Tick (Signal N) :=
  let x := locate R j
  let u := later R (t.dag.atEvent (j.val+1)) x.value 0
  ⟨f (x.value,index q u.value),x.steps + u.steps + 9⟩

theorem token_value (t : Transcript (User m)) (j : Slot q) :
    (token f (records t.log) t j).value = f (key t (.inr j)) := by
  simp only [token,locate_value,later_value,key,count_later]

def scan (t : Transcript (User m)) : Tick (Slot q → Signal N) :=
  let data := extract t.log
  let values := Cost.Path.table (token f data.value t)
  ⟨values.value,data.steps + values.steps + (m+1)*(q+2)*3 + 4⟩

theorem scan_eq (t : Transcript (User m)) (j : Slot q) :
    (scan f t).value j = f (key t (.inr j)) := by
  simp only [scan,Cost.Path.table_value,extract_value,token_value]

def encoder : Encoder m q N where
  initial b := f (b,0)
  run := scan f
  past j _ _ eq := by rw [scan_eq,scan_eq,key_same eq]

theorem label (t : Transcript (User m)) (c : Coord m q) :
    (encoder f).label t c = f (key t c) := by
  cases c with
  | inl => rfl
  | inr j => exact scan_eq f t j

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
