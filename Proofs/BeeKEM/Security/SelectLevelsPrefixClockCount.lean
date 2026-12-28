module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

open Timing (counter EntryLog)
open Turns (visible atSlot checkpoint)

def cut (t : Transcript (User m)) (i : Slot q) (x : User m) (s : View) :=
  max (i.val+1) (lastAdd t.log s x)

noncomputable def early (t : Transcript (User m)) (i : Slot q) (x : User m) (s : View) :=
  (Security.rotations t.log s x).filter (· ≤ cut t i x s)

noncomputable def extra (t : Transcript (User m)) (i : Slot q) (x : User m) (s : View) :=
  early t i x s \ Security.rotations t.log (t.dag.atEvent (i.val+1)) x

theorem early_add :
    (early t i x s).card + later t.log s x (cut t i x s) = counter t.log s x := by
  rw [Timing.counter_eq,Scan.later_eq,early]
  simpa only [not_le] using card_filter_add_card_filter_not
    (s := Security.rotations t.log s x) (· ≤ cut t i x s)

theorem sub_early (sub : Security.rotations t.log (t.dag.atEvent (i.val+1)) x ⊆
    Security.rotations t.log s x) :
    Security.rotations t.log (t.dag.atEvent (i.val+1)) x ⊆ early t i x s :=
  fun _ mem ↦ mem_filter.mpr ⟨sub mem,(Cone.le_event (mem_rotations.mp mem).1).trans
    (le_max_left ..)⟩

variable (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (leak : Query.compromise x s ∈ t.log)
include log up leak

theorem count_eq (le : atSlot t i x ≤ counter t.log s x) :
    atSlot t i x + (extra t i x s).card + later t.log s x (cut t i x s) =
      counter t.log s x := by
  have sub := sub_early ((log.prefix_iff (log.toActual.event (Nat.succ_pos _) up)
    (log.toActual.snapshot leak)).mpr le)
  rw [add_comm (atSlot t i x),atSlot,Timing.counter_eq,extra,
    card_sdiff_add_card_eq_card sub,early_add]

theorem count_le (some : 0 < later t.log s x (cut t i x s)) :
    atSlot t i x ≤ counter t.log s x := by
  by_contra! low
  have sub := (log.prefix_iff (log.toActual.snapshot leak)
    (log.toActual.event (Nat.succ_pos _) up)).mpr low.le
  rw [Scan.later_eq,card_pos] at some
  obtain ⟨e,mem⟩ := some
  obtain ⟨inSet,lt⟩ := mem_filter.mp mem
  exact lt.not_ge ((Cone.le_event (mem_rotations.mp (sub inSet)).1).trans (le_max_left ..))

theorem rank_iff (pos : 0 < k) :
    k ≤ later t.log s x (cut t i x s) ↔
      atSlot t i x + (extra t i x s).card + k ≤ counter t.log s x := by
  constructor
  · intro ok
    have eq := count_eq log up leak (count_le log up leak (pos.trans_le ok))
    omega
  intro ok
  have eq := count_eq log up leak (by omega)
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
