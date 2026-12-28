module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonBound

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

open Select.Meter.Log (Tables records rotated rotated_value rotated_steps)
open Select.Meter (first_value first_steps)

def author (t : Transcript (User m)) (j : Slot q) :=
  ((List.finRange (m+1)).find? fun x ↦ decide ((x,j.val+1) ∈ Scan.updates t.log)).getD 0

theorem author_same (eq : Joint (j.val+1) t r) : author t j = author r j := by
  have same : (fun x ↦ decide ((x,j.val+1) ∈ Scan.updates t.log)) =
      fun x ↦ decide ((x,j.val+1) ∈ Scan.updates r.log) := by
    funext x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Scan.mem_updates,Scan.mem_updates]
    exact update eq (Nat.succ_pos _) le_rfl
  rw [author,author,same]

theorem author_of (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    author t j = b := by
  unfold author
  cases eq : (List.finRange (m+1)).find? _ with
  | none => exact (List.find?_eq_none.mp eq b (List.mem_finRange b)
      (decide_eq_true (Scan.mem_updates.mpr rot))).elim
  | some x =>
    have mark := List.find?_some eq
    have up := Scan.mem_updates.mp (of_decide_eq_true mark)
    exact run.log.toActual.unique _ (Nat.succ_pos _) _ _ up rot

def locate (R : Select.Meter.Log.Tables m) (j : Slot q) : Tick (User m) :=
  let pick := Select.Meter.first (fun x ↦ rotated R x (j.val+1)) (List.finRange (m+1))
  ⟨pick.value.getD 0,pick.steps + 2⟩

theorem locate_value (t : Transcript (User m)) (j : Slot q) :
    (locate (records t.log) j).value = author t j := by
  simp only [locate,first_value,rotated_value,author,records]

def locateFee (m q : Nat) := Cost.scanBound (m+1) (Cost.scanBound (q+2) 3) + 2

theorem locate_steps {R : Select.Meter.Log.Tables m} (ok : Select.Meter.Log.Fits R (q+2)) :
    (locate R j).steps ≤ locateFee m q :=
  Nat.add_le_add_right (first_steps List.length_finRange.le fun _ _ ↦ rotated_steps _ _ _ ok) _

theorem locate_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound fun z ↦ locateFee (m z) (q z) :=
  (Cost.scan_poly (pm.add (PolyBound.const 1))
    (Cost.scan_poly (pq.add (PolyBound.const 2)) (PolyBound.const 3))).add (PolyBound.const 2)

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
