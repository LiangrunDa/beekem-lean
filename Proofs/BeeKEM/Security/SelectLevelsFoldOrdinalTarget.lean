module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalFee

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

open TracePlan (stale required recent mem_chosen)

theorem order_eq (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (rot : Query.update b (j.val+1) ∈ t.log)
    (last : Archive.LastRotation t.dag t.log (i.val+1) b (j.val+1)) :
    atSlot t j b = atSlot t i b := by
  apply le_antisymm (Timing.counter_mono (t.dag.event_subset (t.dag.event_closed _) last.1))
  exact (run.log.latest_seen (run.log.toActual.event (Nat.succ_pos _) up)
    (run.log.toActual.event (Nat.succ_pos _) ⟨b,rot⟩) last rot).mp (mem_insert_self ..)

theorem need_eq (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (mem : j ∈ Cuts.old hh i t) (fresh : j ∉ (stale hh i t).toRight) :
    ∃ b, Query.update b (j.val+1) ∈ t.log ∧ atSlot t j b = atSlot t i b := by
  have on := mem_chosen.mp (mem_toRight.mp (mem_erase.mp mem).2)
  have now := TracePlan.recent_of_not_stale hit.2.2 on (fun old ↦ fresh (mem_toRight.mpr old))
  obtain ⟨⟨b,rot⟩,last⟩ := TracePlan.row_recent.mp now
  exact ⟨b,rot,order_eq run hit.2.2 rot (last b rot)⟩

theorem held_ne (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (mem : j ∈ Cuts.held k i t) :
    ∃ b, Query.update b (j.val+1) ∈ t.log ∧ atSlot t j b ≠ atSlot t i b := by
  have lt : j < i := Replay.Nearby.before (mem_inter.mp (mem_toRight.mp mem)).1
  have no := (Cuts.row_off lt).mp mem
  rw [← Bool.not_eq_true,Common.Pack.Labeling.permitted_row] at no
  push Not at no
  obtain ⟨b,s,leak,seen,up,small⟩ := no
  have low := lt_of_le_of_lt Scan.later_le small
  have eq := Turns.split_at run.log leak up seen
  have gap : Timing.Gap k (atSlot t i b) (Timing.counter t.log s b) :=
    (Turns.checkpoint hit).gap run.log hit.1.1 leak ⟨_,seen,b,up⟩
  unfold Timing.Gap at gap
  exact ⟨b,up,by omega⟩

theorem same_slot {l : Slot q} (run : Replay.RealLog q hh k t)
    (x : Query.update b (j.val+1) ∈ t.log) (y : Query.update b (l.val+1) ∈ t.log)
    (eq : atSlot t j b = atSlot t l b) : j = l := by
  exact le_antisymm (le_of_not_gt fun lt ↦ eq.le.not_gt ((Turns.rank_lt run.log y x).mpr lt))
    (le_of_not_gt fun lt ↦ eq.ge.not_gt ((Turns.rank_lt run.log x y).mpr lt))

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
