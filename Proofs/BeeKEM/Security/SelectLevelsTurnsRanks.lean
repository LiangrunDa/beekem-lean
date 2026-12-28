module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

theorem prior (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : (required hh i t).leaves.row j = true) :
    atSlot t j b ≤ atSlot t i b := by
  have mem := Cone.required_mem run up (a := j) (of_decide_eq_true on)
  exact Timing.counter_mono (t.dag.event_subset (t.dag.event_closed _) mem)

theorem pos_at (rot : Query.update b (j.val+1) ∈ t.log) : 0 < atSlot t j b :=
  Timing.counter_pos.mpr ⟨_,(Archive.LastRotation.self t.dag t.log (j.val+1) b).1,rot⟩

theorem rank_lt (log : EntryLog t.dag t.log)
    (first : Query.update b (j.val+1) ∈ t.log) (second : Query.update b (l.val+1) ∈ t.log) :
    atSlot t j b < atSlot t l b ↔ j < l := by
  have sub {d e : Slot q} (left : Query.update b (d.val+1) ∈ t.log)
      (right : Query.update b (e.val+1) ∈ t.log)
      (le : atSlot t d b ≤ atSlot t e b) : d ≤ e := by
    have mem := (log.latest_seen (log.toActual.event (Nat.succ_pos _) ⟨b,left⟩)
      (log.toActual.event (Nat.succ_pos _) ⟨b,right⟩)
      (Archive.LastRotation.self t.dag t.log _ b) left).mpr le
    exact Nat.le_of_succ_le_succ (Cone.le_event mem)
  constructor
  · intro lt
    refine lt_of_le_of_ne (sub first second lt.le) ?_
    rintro rfl
    exact (lt_irrefl _) lt
  exact fun lt ↦ lt_of_not_ge fun le ↦ lt.not_ge (sub second first le)

theorem seen_iff (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (rot : Query.update b (j.val+1) ∈ t.log) :
    j.val+1 ∈ s ↔ atSlot t j b ≤ counter t.log s b :=
  log.latest_seen (log.toActual.event (Nat.succ_pos _) ⟨b,rot⟩)
    (log.toActual.snapshot leak) (Archive.LastRotation.self t.dag t.log _ b) rot

theorem split_at (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (rot : Query.update b (j.val+1) ∈ t.log) (seen : j.val+1 ∈ s) :
    atSlot t j b + Scan.later t.log s b (j.val+1) = counter t.log s b := by
  rw [Scan.later_eq]
  exact log.counter_split (log.toActual.event (Nat.succ_pos _) ⟨b,rot⟩)
    (log.toActual.snapshot leak) (Archive.LastRotation.self t.dag t.log _ b) rot seen

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
