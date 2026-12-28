module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsAll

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

def atSlot (t : Transcript (User m)) (i : Slot q) (b : User m) :=
  counter t.log (t.dag.atEvent (i.val+1)) b

def visible (t : Transcript (User m)) (s : View) := ∃ o ∈ s, IsUpdate t.log o

theorem checkpoint (hit : Screen.Accept k i.val t) : Checkpoint t.log (i.val+1) :=
  ⟨hit.2.1,Nat.succ_pos _,hit.2.2⟩

theorem witness_iff (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    Witness t.dag t.log (i.val+1) b s ↔
      visible t s ∧ atSlot t i b ≤ counter t.log s b := by
  refine ⟨fun yes ↦ ?_,fun h ↦ Timing.Witness.of_counter log (checkpoint hit) leak h.1 h.2⟩
  obtain ⟨e,mem,up,_⟩ := yes.2
  refine ⟨⟨e,mem,up⟩,le_of_not_gt fun small ↦ ?_⟩
  have view := log.toActual.snapshot leak
  have live := log.toActual.event (Nat.succ_pos _) hit.2.2
  have sub := (log.prefix_iff view live).mpr small.le
  have le := yes.difference hit.1.1 leak view.closed
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at le
  exact pos.not_ge le

theorem all_iff (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    AllPCS t.dag t.log (i.val+1) b s ↔
      ¬ visible t s ∨ counter t.log s b < atSlot t i b := by
  have step := (Lineage.witness_iff (g := t.dag) (b := b) (s := s) hit.2.1).symm.trans
    (witness_iff log hit pos leak)
  rw [← not_iff_not,step,not_or,not_not,not_lt]

theorem advanced (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    ¬ AllPCS t.dag t.log (i.val+1) b s ↔ atSlot t i b+k ≤ counter t.log s b := by
  rw [← Lineage.witness_iff hit.2.1,witness_iff log hit pos leak]
  constructor
  · rintro ⟨seen,high⟩
    exact ((checkpoint hit).gap log hit.1.1 leak seen).resolve_left (not_lt.mpr high)
  intro high
  exact ⟨Timing.counter_seen (show 0 < counter t.log s b by omega),by omega⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
