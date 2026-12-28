module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkKind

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
open Turns (visible atSlot)
open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_steps first_value)
open Wide.Select.Meter.Log (Tables records Fits extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)

variable {N : Nat} {R : Tables m}

noncomputable def parallel (t : Transcript (User m)) (i : Slot q) (x : User m) (s : View) :=
  ((Security.rotations t.log s x).filter (· ≤ i.val+1)) \
    Security.rotations t.log (t.dag.atEvent (i.val+1)) x

theorem mem_parallel {e : Nat} :
    e ∈ parallel t i x s ↔ e ∈ s ∧ Query.update x e ∈ t.log ∧ e < i.val+1 ∧
      Concurrent t.dag (i.val+1) e := by
  rw [parallel,mem_sdiff,mem_filter,mem_rotations,mem_rotations]
  constructor
  · rintro ⟨⟨⟨seen,up⟩,le⟩,out⟩
    have away : e ∉ t.dag.atEvent (i.val+1) := fun mem ↦ out ⟨mem,up⟩
    have ne : i.val+1 ≠ e := fun eq ↦ away (eq ▸ mem_insert_self _ _)
    exact ⟨seen,up,lt_of_le_of_ne le ne.symm,ne,
      fun before ↦ le.not_gt (t.dag.ranked before),fun before ↦ away (mem_insert_of_mem before)⟩
  rintro ⟨seen,up,lt,_,_,absent⟩
  exact ⟨⟨⟨seen,up⟩,lt.le⟩,fun mem ↦
    absent ((mem_insert.mp mem.1).resolve_left lt.ne)⟩

variable (log : EntryLog t.dag t.log) (up : IsUpdate t.log (i.val+1))
    (leak : Query.compromise x s ∈ t.log)
include log up leak

theorem parallel_eq (le : atSlot t i x ≤ counter t.log s x) :
    atSlot t i x + (parallel t i x s).card + later t.log s x (i.val+1) = counter t.log s x := by
  have sub : Security.rotations t.log (t.dag.atEvent (i.val+1)) x ⊆
      (Security.rotations t.log s x).filter (· ≤ i.val+1) := by
    have inc := (log.prefix_iff (log.toActual.event (Nat.succ_pos _) up)
      (log.toActual.snapshot leak)).mpr le
    exact fun _ mem ↦ mem_filter.mpr ⟨inc mem,Cone.le_event (mem_rotations.mp mem).1⟩
  rw [add_comm (atSlot t i x),atSlot,Timing.counter_eq,parallel,card_sdiff_add_card_eq_card sub,
    Scan.later_eq,Timing.counter_eq]
  simpa only [not_le] using card_filter_add_card_filter_not
    (s := Security.rotations t.log s x) (· ≤ i.val+1)

theorem behind_zero (le : counter t.log s x ≤ atSlot t i x) :
    later t.log s x (i.val+1) = 0 := by
  have sub := (log.prefix_iff (log.toActual.snapshot leak)
    (log.toActual.event (Nat.succ_pos _) up)).mpr le
  rw [Scan.later_eq,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro e mem
  obtain ⟨inSet,lt⟩ := mem_filter.mp mem
  exact lt.not_ge (Cone.le_event (mem_rotations.mp (sub inSet)).1)

omit log up leak in
theorem joined_after (ok : k ≤ later t.log s x (i.val+1))
    (bad : later t.log s x (cut t i x s) < k) :
    (∃ a e, e ∈ s ∧ Query.add a x e ∈ t.log ∧ i.val+1 < e) ∧
      later t.log s x (lastAdd t.log s x) < k := by
  have lt : i.val+1 < lastAdd t.log s x := by
    by_contra! le
    rw [cut,max_eq_left le] at bad
    exact bad.not_ge ok
  rw [cut,max_eq_right lt.le] at bad
  refine ⟨?_,bad⟩
  by_contra! none
  apply lt.not_ge
  apply Nat.le_of_lt_succ
  exact (Scan.lastAdd_lt (Nat.succ_pos _)).mpr fun e seen a add ↦
    Nat.lt_succ_of_le (none a e seen add)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
