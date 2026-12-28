module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsSegment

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

variable {M : Mask m q}

def demand (M : Mask m q) (t : Transcript (User m)) (b : User m) :=
  let slots := univ.filter fun j ↦ M.row j = true ∧ (b,j.val+1) ∈ Scan.updates t.log
  let rows := slots.image fun j ↦ atSlot t j b
  if M.initial b then insert 0 rows else rows

theorem mem_demand :
    r ∈ demand M t b ↔
      (M.initial b = true ∧ r = 0) ∨
      ∃ j, M.row j = true ∧ Query.update b (j.val+1) ∈ t.log ∧ r = atSlot t j b := by
  simp only [demand]
  split <;> rename_i test <;>
    simp only [test,mem_insert,mem_image,mem_filter,mem_univ,Scan.mem_updates,true_and]
  all_goals grind

theorem outside_iff (log : EntryLog t.dag t.log) :
    M.OutsideWallet t.log k ↔ ∀ b, Disjoint (demand M t b) (bans k t b) := by
  constructor
  · intro ok b
    apply disjoint_left.mpr
    intro r mark bad
    obtain ⟨s,leak,mem⟩ := mem_bans.mp bad
    obtain ⟨ini,row⟩ := ok b s leak
    rcases mem_demand.mp mark with ⟨on,rfl⟩ | ⟨j,on,rot,rfl⟩
    · exact (initial_iff.mpr (zero_segment.mp mem)).not_ge (ini on)
    obtain ⟨seen,lt⟩ := (at_segment log leak rot).mp mem
    exact lt.not_ge (row j on seen rot)
  intro ok b s leak
  constructor
  · intro on
    exact le_of_not_gt fun bad ↦ disjoint_left.mp (ok b)
      (mem_demand.mpr (.inl ⟨on,rfl⟩))
      (mem_bans.mpr ⟨s,leak,zero_segment.mpr (initial_iff.mp bad)⟩)
  intro j on seen rot
  exact le_of_not_gt fun bad ↦ disjoint_left.mp (ok b)
    (mem_demand.mpr (.inr ⟨j,on,rot,rfl⟩))
    (mem_bans.mpr ⟨s,leak,(at_segment log leak rot).mpr ⟨seen,bad⟩⟩)

def want (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  demand (required hh i t).leaves t b

theorem mem_want : r ∈ want hh i t b ↔
    ((required hh i t).initial b = true ∧ r = 0) ∨
      ∃ j, needs hh i t b j ∧ r = atSlot t j b := by
  rw [want,mem_demand]
  simp only [needs,and_assoc]
  rfl

theorem want_le (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : r ∈ want hh i t b) : r ≤ atSlot t i b := by
  rcases mem_want.mp mem with ⟨_,rfl⟩|⟨_,on,rfl⟩
  · exact Nat.zero_le _
  exact prior run up on.1

theorem checked_disjoint (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t) :
    CheckedOld hh k i t ↔ ∀ b, Disjoint (want hh i t b) (bans k t b) :=
  (TracePlan.checked_old_iff log.toActual hit).trans (outside_iff log)

theorem fault_iff (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log) :
    fault hh k i t b s ↔ ∃ r ∈ want hh i t b, r ∈ segment k t s b := by
  constructor
  · rintro (⟨on,bad⟩|⟨j,need,bad⟩)
    · exact ⟨0,mem_want.mpr (.inl ⟨on,rfl⟩),zero_segment.mpr bad⟩
    exact ⟨_,mem_want.mpr (.inr ⟨j,need,rfl⟩),
      (at_segment log leak need.2).mpr ((row_iff log leak need.2).mpr bad)⟩
  rintro ⟨_,mem,bad⟩
  rcases mem_want.mp mem with ⟨on,rfl⟩|⟨j,need,rfl⟩
  · exact .inl ⟨on,zero_segment.mp bad⟩
  exact .inr ⟨j,need,(row_iff log leak need.2).mp ((at_segment log leak need.2).mp bad)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
