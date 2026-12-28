module

public import Proofs.BeeKEM.Security.SelectLevelsRecentCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {r k R : Nat}
    {a : Coord m q} {hh : 0 < h}

variable {s : View}

def ReadyView (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View) : Prop :=
  (∃ o ∈ s, IsUpdate t.log o) ∧ JoinsBefore t.dag t.log (i.val+1) s x

theorem ready_iff :
    (Scan.sawUpdate t.log s && Scan.joinsBefore t.dag t.log (i.val+1) s x) = true ↔
      ReadyView i t x s := by
  rw [Bool.and_eq_true,Scan.sawUpdate_iff,Scan.joinsBefore_iff,ReadyView]

def CheckedOld (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (Sum.inl x ∈ stale hh i t ∨
        ((required hh i t).initial x = true ∧ ¬ ReadyView i t x s) →
      k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x)) ∧
    ∀ j, Sum.inr j ∈ stale hh i t → j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      k ≤ Scan.issuedAfter t.log s x (j.val+1)

theorem checked_old (free : (required hh i t).leaves.OutsideWallet t.log k) :
    CheckedOld hh k i t := by
  intro x s leak
  obtain ⟨ini,row⟩ := free x s leak
  refine ⟨?_,fun j old ↦ row j (mem_stale.mp old).2.1⟩
  rintro (old|⟨on,_⟩)
  · exact ini (mem_stale.mp old).2.1
  exact ini on

variable (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
include log hit

theorem enough_initial (leak : Query.compromise x s ∈ t.log)
    (new : Sum.inl x ∈ recent i t) (ready : ReadyView i t x s) :
    k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x) := by
  rw [Scan.later_eq]
  exact (Timing.Witness.of_absent hit.2.1 ready.1 (initial_recent.mp new)).leaf_count
    log hit.1.1 leak ready.2

theorem enough_row (leak : Query.compromise x s ∈ t.log)
    (new : Sum.inr j ∈ recent i t) (seen : j.val+1 ∈ s)
    (up : Query.update x (j.val+1) ∈ t.log) :
    k ≤ Scan.issuedAfter t.log s x (j.val+1) := by
  have last := (row_recent.mp new).2 x up
  apply le_trans _ Scan.later_le
  rw [Scan.later_eq]
  exact (Timing.Witness.of_latest hit.2.1 seen up last).row_count log hit.1.1 leak seen up last.1

theorem checked_old_iff :
    CheckedOld hh k i t ↔ (required hh i t).leaves.OutsideWallet t.log k := by
  refine ⟨?_,checked_old⟩
  intro ok x s leak
  obtain ⟨ini,row⟩ := ok x s leak
  constructor
  · intro on
    by_cases old : Sum.inl x ∈ stale hh i t
    · exact ini (.inl old)
    by_cases ready : ReadyView i t x s
    · exact enough_initial log hit leak (recent_of_not_stale hit.2.2 on old) ready
    exact ini (.inr ⟨on,ready⟩)
  intro j on seen up
  by_cases old : Sum.inr j ∈ stale hh i t
  · exact row j old seen up
  exact enough_row log hit leak (recent_of_not_stale hit.2.2 on old) seen up

theorem checked_iff_le : CheckedOld hh k i t ↔ (k : WithTop Nat) ≤ ceiling hh i t :=
  (checked_old_iff log hit).trans outside_iff
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
