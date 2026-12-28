module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinal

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

open Select.Meter.Log (records extract extract_value rotated rotated_value later later_value)

def index (q d : Nat) : Fin (q+2) := ⟨d % (q+2),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem index_eq {d : Nat} (le : d ≤ q+1) : (index q d).val = d :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)

theorem count_later (t : Transcript (User m)) (j : Slot q) (b : User m) :
    count t j b = Scan.later t.log (t.dag.atEvent (j.val+1)) b 0 := by
  unfold count Timing.counter Scan.later
  congr 1
  ext u
  simp only [mem_filter,mem_erase,Nat.pos_iff_ne_zero]
  tauto

structure Chart (m q : Nat) where
  initial : User m → Bool
  mark : User m → Fin (q+2) → Bool

namespace Chart

variable (D : Chart m q)

def cell (R : Select.Meter.Log.Tables m) (t : Transcript (User m)) (j : Slot q) (b : User m) : Tick Bool :=
  let yes := rotated R b (j.val+1)
  let num := later R (t.dag.atEvent (j.val+1)) b 0
  ⟨yes.value && D.mark b (index q num.value),yes.steps + num.steps + 9⟩

def row (t : Transcript (User m)) (j : Slot q) : Tick Bool :=
  let data := extract t.log
  let test := Cost.someOf (List.finRange (m+1)) (D.cell data.value t j)
  ⟨test.value,data.steps + test.steps + 4⟩

theorem row_iff : (D.row t j).value = true ↔
    ∃ b, Query.update b (j.val+1) ∈ t.log ∧ D.mark b (index q (count t j b)) = true := by
  simp only [row,extract_value,Cost.someOf_true,List.mem_finRange,true_and,cell,
    Bool.and_eq_true,rotated_value,later_value,decide_eq_true_eq,count_later]
  simp only [records,Scan.mem_updates]

def policy : Policy m q where
  initial := D.initial
  rows t j := (D.row t j).value
  past j t r eq := by
    rw [Bool.eq_iff_iff,D.row_iff,D.row_iff]
    exact exists_congr fun b ↦ and_congr (update eq (Nat.succ_pos _) le_rfl)
      (by rw [same eq b])

theorem selected (run : Replay.RealLog q hh k t) (rot : Query.update b (j.val+1) ∈ t.log) :
    D.policy.rows t j = D.mark b (index q (atSlot t j b)) := by
  rw [Bool.eq_iff_iff]
  change (D.row t j).value = true ↔ _
  rw [row_iff]
  simp only [actual run (show IsUpdate t.log (j.val+1) from ⟨b,rot⟩)]
  constructor
  · rintro ⟨x,up,yes⟩
    exact run.log.toActual.unique _ (Nat.succ_pos _) _ _ up rot ▸ yes
  exact fun yes ↦ ⟨b,rot,yes⟩

def reader : Reader D.policy where
  run t := Cost.Path.table (D.row t)
  correct t := by rw [Cost.Path.table_value]; rfl

end Chart

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
