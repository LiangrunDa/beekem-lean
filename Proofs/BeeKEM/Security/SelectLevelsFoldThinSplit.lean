module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinReturn

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem no_lag (few : thin i t (t.dag.atEvent (i.val+1))) : ¬ Renewal.Lag k i t b s := by
  intro lag
  have pos := run.log.toActual.event (Nat.succ_pos _) hit.2.2
  obtain ⟨j,hj,own,_,l,hl,lt,_,add⟩ := (Renewal.missing_pair run pos).mp lag.1
  obtain ⟨_,w,log,auth,_⟩ := sample run hit.2.2
  obtain ⟨_,top⟩ := hit.2.2
  have seen := (update_of_log log (Nat.succ_pos _) top).1
  have sub := w.net.dag.event_subset w.closed seen
  have closed := w.net.dag.event_closed (i.val+1)
  rw [log.graph] at sub
  have cl : w.net.dag.Closed (t.dag.atEvent (i.val+1)) := by rw [← log.graph]; exact closed
  exact thin_return log sub cl auth hit.2.2 few hj hl lt (lt.trans_le (Cone.le_event hl)).ne own add

theorem no_excess (leak : Query.compromise b s ∈ t.log) (few : thin i t s) :
    ¬ Renewal.Excess k i t b s := by
  intro excess
  have pos := run.log.toActual.snapshot leak
  obtain ⟨j,hj,own,out,l,hl,lt,_,add⟩ := (Renewal.missing_pair run pos).mp excess.missing
  have ne : j ≠ i.val+1 := fun eq ↦ out (eq.symm ▸ mem_insert_self ..)
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    have log := Roster.aligned_derived D k (x,y) w B f
    have auth := ProximityLog.derived D k (x,y) w B f
    obtain ⟨sub,closed⟩ := Lineage.views hh K e f k x y w B b s leak
    exact thin_return log sub closed auth hit.2.2 few hj hl lt ne own add

theorem visible_need (few : thin i t (t.dag.atEvent (i.val+1)))
    (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log)
    (lit : Turns.visible t s) :
    Scan.later t.log s b (Scan.lastAdd t.log s b) < k ↔
      ¬ thin i t s ∧ ¬ Renewal.Anchored t b s ∧ Renewal.Excess k i t b s := by
  have eq := Renewal.split run hit on leak lit
  constructor
  · intro short
    have excess := (eq.mp short).resolve_left (no_lag run hit few)
    exact ⟨fun low ↦ no_excess run hit leak low excess,
      fun yes ↦ short.not_ge (yes.enough run.log hit.1.1 leak lit),excess⟩
  exact fun yes ↦ eq.mpr (.inr yes.2.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
