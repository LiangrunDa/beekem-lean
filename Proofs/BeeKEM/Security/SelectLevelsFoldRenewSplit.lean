module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRenewCount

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

def Lag (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) (s : View) : Prop :=
  Missing t b (t.dag.atEvent (i.val+1)) s ∧ counter t.log s b < restart t s b + k

def Excess (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : User m) (s : View) : Prop :=
  counter t.log s b - (atSlot t i b + k) < (earlier t b s \ t.dag.atEvent (i.val+1)).card

theorem Excess.missing (yes : Excess k i t b s) :
    Missing t b s (t.dag.atEvent (i.val+1)) := by
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) yes)
  exact ⟨j,mem_sdiff.mp hj⟩

theorem exclusive (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (leak : Query.compromise b s ∈ t.log) (old : Lag k i t b s) : ¬ Excess k i t b s :=
  fun late ↦ old.1.exclusive log (log.toActual.event (Nat.succ_pos _) up)
    (log.toActual.snapshot leak) late.missing

theorem split (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (on : Sum.inl b ∈ roster i t) (leak : Query.compromise b s ∈ t.log)
    (lit : visible t s) :
    Scan.later t.log s b (Scan.lastAdd t.log s b) < k ↔
      Lag k i t b s ∨ Excess k i t b s := by
  have target := run.log.toActual.event (Nat.succ_pos _) hit.2.2
  have snap := run.log.toActual.snapshot leak
  have gap : counter t.log s b < atSlot t i b ∨ atSlot t i b + k ≤ counter t.log s b :=
    (Turns.checkpoint hit).gap run.log hit.1.1 leak lit
  have sum := Turns.restart_add t s b
  rw [Lag,Excess,missing_iff run.log target snap,target_restart run hit.2.2 on,
    missing_card run.log snap target]
  change _ ↔ _ ∨ _ < restart t s b - atSlot t i b
  omega

theorem irregular (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise b s ∈ t.log) (bad : Lag k i t b s ∨ Excess k i t b s) :
    ¬ Timing.Once t.log b := by
  rcases bad with early | late
  · exact early.1.not_once run (run.log.toActual.event (Nat.succ_pos _) hit.2.2)
  exact late.missing.not_once run (run.log.toActual.snapshot leak)

end Renewal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
