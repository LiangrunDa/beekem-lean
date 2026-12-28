module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

open Turns (visible atSlot)
open Timing (counter)
open Renewal (Lag Excess)

def Cause (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) (s : View)
    (a : Fin 3) : Prop :=
  (a = 0 ∧ ¬ visible t s) ∨ (a = 1 ∧ visible t s ∧ Lag k i t b s) ∨
    (a = 2 ∧ visible t s ∧ Excess k i t b s)

theorem stage_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise b s ∈ t.log) :
    (AncestorCheck.stage (records t.log) t.dag i b s).value = a ↔
      (a = 0 ∧ ¬ visible t s) ∨
      (a = 1 ∧ visible t s ∧ counter t.log s b < atSlot t i b) ∨
      (a = 2 ∧ visible t s ∧ atSlot t i b ≤ counter t.log s b) := by
  simp only [AncestorCheck.stage]
  by_cases lit : visible t s
  · have seen := PrefixClock.sees_iff.mpr lit
    by_cases le : atSlot t i b ≤ counter t.log s b
    · have whole := (PrefixClock.complete_iff run.log hit.2.2 leak).mpr le
      simp [seen,whole,lit,le,eq_comm]
    have part := (PrefixClock.complete_iff run.log hit.2.2 leak).not.mpr le
    simp [seen,part,lit,le,not_le.mp le,eq_comm]
  have no := PrefixClock.sees_iff.not.mpr lit
  simp [no,lit,eq_comm]

theorem cause_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log) :
    Scan.later t.log s b (Scan.lastAdd t.log s b) < k ∧
      (AncestorCheck.stage (records t.log) t.dag i b s).value = a ↔ Cause k i t b s a := by
  rw [stage_iff run hit leak,Cause]
  by_cases lit : visible t s
  · have old : Renewal.Missing t b (t.dag.atEvent (i.val+1)) s ↔
        counter t.log s b < atSlot t i b := by
      rw [Renewal.missing_iff run.log (run.log.toActual.event (Nat.succ_pos _) hit.2.2)
        (run.log.toActual.snapshot leak),Renewal.target_restart run hit.2.2 on]
    have lag : Lag k i t b s → counter t.log s b < atSlot t i b := fun x ↦ old.mp x.1
    have late : Excess k i t b s → atSlot t i b ≤ counter t.log s b := fun x ↦
      not_lt.mp (old.not.mp (x.missing.exclusive run.log (run.log.toActual.snapshot leak)
        (run.log.toActual.event (Nat.succ_pos _) hit.2.2)))
    rw [Renewal.split run hit on leak lit]
    grind
  have zero : counter t.log s b = 0 := Turns.zero_of_blind lit
  have sum := Turns.restart_add t s b
  have bad : Scan.later t.log s b (Scan.lastAdd t.log s b) < k := by omega
  simp [lit,bad]

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
