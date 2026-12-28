module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsExtra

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

def needs (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m) (j : Slot q) :=
  (required hh i t).leaves.row j = true ∧ Query.update b (j.val+1) ∈ t.log

def initial (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : User m) (s : View) :=
  (required hh i t).initial b = true ∧ counter t.log s b < restart t s b + k

def held (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : User m) (s : View) (j : Slot q) :=
  needs hh i t b j ∧ atSlot t j b ≤ counter t.log s b ∧
    counter t.log s b + extra t s b (j.val+1) < atSlot t j b + k

def fault (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (b : User m) (s : View) :=
  initial hh k i t b s ∨ ∃ j, held hh k i t b s j

theorem checked_iff (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t) :
    CheckedOld hh k i t ↔ ∀ b s, Query.compromise b s ∈ t.log → ¬ fault hh k i t b s := by
  rw [TracePlan.checked_old_iff log.toActual hit]
  constructor
  · intro ok b s leak bad
    obtain ⟨ini,row⟩ := ok b s leak
    rcases bad with ⟨on,lt⟩ | ⟨j,⟨on,rot⟩,rest⟩
    · exact (initial_iff.mpr lt).not_ge (ini on)
    obtain ⟨seen,lt⟩ := (row_iff log leak rot).mpr rest
    exact lt.not_ge (row j on seen rot)
  intro ok b s leak
  constructor
  · exact fun on ↦ le_of_not_gt fun lt ↦ ok b s leak (.inl ⟨on,initial_iff.mp lt⟩)
  intro j on seen rot
  exact le_of_not_gt fun lt ↦ ok b s leak
    (.inr ⟨j,⟨on,rot⟩,(row_iff log leak rot).mp ⟨seen,lt⟩⟩)

theorem held_early (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise b s ∈ t.log) (bad : held hh k i t b s j) :
    0 < counter t.log s b ∧ counter t.log s b < atSlot t i b := by
  obtain ⟨⟨on,rot⟩,seen,lt⟩ := bad
  have pos := (pos_at rot).trans_le seen
  refine ⟨pos,?_⟩
  have prior' : atSlot t j b ≤ atSlot t i b := prior run hit.2.2 on
  exact ((checkpoint hit).gap run.log hit.1.1 leak (Timing.counter_seen pos)).resolve_right
    (fun le ↦ lt.not_ge (((Nat.add_le_add_right prior' k).trans le).trans (Nat.le_add_right ..)))

theorem held_unasked (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise b s ∈ t.log) (bad : held hh k i t b s j) :
    ¬ Timing.Asked t.log (j.val+1) := by
  rintro ask
  obtain ⟨⟨_,rot⟩,seen,lt⟩ := bad
  have point : Checkpoint t.log (j.val+1) := ⟨ask,Nat.succ_pos _,b,rot⟩
  have le := (point.gap log hit.1.1 leak
    (Timing.counter_seen ((pos_at rot).trans_le seen))).resolve_left (not_lt.mpr seen)
  exact lt.not_ge (le.trans (Nat.le_add_right ..))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
