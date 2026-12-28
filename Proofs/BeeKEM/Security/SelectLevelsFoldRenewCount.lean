module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewAnchor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Timing (counter Positive EntryLog)
open Turns (atSlot restart visible)

namespace Renewal

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k w : Nat}
    {s v : View} {b : User m} {e d : Nat}

theorem behind_card (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log) :
    (earlier t b (t.dag.atEvent (i.val+1)) \ s).card = atSlot t i b - counter t.log s b := by
  rw [missing_card run.log (run.log.toActual.event (Nat.succ_pos _) up)
    (run.log.toActual.snapshot leak),target_restart run up on]

theorem shortfall (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (leak : Query.compromise b s ∈ t.log) (lit : visible t s)
    (point : Timing.Checkpoint t.log d)
    (upto : counter t.log (t.dag.atEvent d) b ≤ counter t.log s b) :
    k - Scan.later t.log s b (Scan.lastAdd t.log s b) ≤ (earlier t b s \ t.dag.atEvent d).card := by
  rw [missing_card log (log.toActual.snapshot leak) (log.toActual.event point.2.1 point.2.2)]
  have high := (point.gap log safe leak lit).resolve_left upto.not_gt
  have eq := Turns.restart_add t s b
  omega

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
