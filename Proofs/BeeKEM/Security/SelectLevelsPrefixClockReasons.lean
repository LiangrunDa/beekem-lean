module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockCount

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

open Lineage (AllPCS)

def surplus (t : Transcript (User m)) (k : Nat) (i : Slot q) (x : User m) (s : View) :=
  counter t.log s x - (atSlot t i x + k)

def Early (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View) :=
  AllPCS t.dag t.log (i.val+1) x s

def Excess (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) (s : View) :=
  ¬ Early i t x s ∧ surplus t k i x s < (extra t i x s).card

def Stable (i : Slot q) (t : Transcript (User m)) :=
  ∀ x s, Query.compromise x s ∈ t.log → visible t s ∧
    early t i x s = Security.rotations t.log (t.dag.atEvent (i.val+1)) x

variable (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t) (pos : 0 < k)

include log hit pos in
theorem enough_iff (leak : Query.compromise x s ∈ t.log) :
    k ≤ later t.log s x (cut t i x s) ↔
      ¬ Early i t x s ∧ (extra t i x s).card ≤ surplus t k i x s := by
  rw [rank_iff log hit.2.2 leak pos,Early,Turns.advanced log hit pos leak,surplus]
  omega

include log hit pos in
theorem reasons :
    ¬ Clear k (i.val+1) t.log ↔
      ∃ x s, Query.compromise x s ∈ t.log ∧ (Early i t x s ∨ Excess k i t x s) := by
  simp only [Clear,not_forall,exists_prop]
  refine exists_congr fun x ↦ exists_congr fun s ↦ and_congr_right fun leak ↦ ?_
  change ¬ k ≤ later t.log s x (cut t i x s) ↔ _
  rw [enough_iff log hit pos leak,Excess]
  by_cases h : Early i t x s <;> simp [h]

include log hit in
theorem Stable.clear (yes : Stable i t) : Clear k (i.val+1) t.log := by
  intro x s leak
  obtain ⟨vis,eq⟩ := yes x s leak
  have step := (checkpoint hit).gap log hit.1.1 leak vis
  have accounts := early_add (t := t) (i := i) (x := x) (s := s)
  rw [eq,← Timing.counter_eq] at accounts
  change k ≤ later t.log s x (cut t i x s)
  unfold Timing.Gap at step
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
