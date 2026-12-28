module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRoutePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

open Turns (demand mem_demand want bans)
open Online (Covers)
open Online.Adaptive.Ordinal (author author_of author_same)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {F : Fin n → Policy m q} {x : Route m n}

open RunBook.Repair (Script exact_expense)

def unavoidable (F : Fin n → Policy m q) (hh : 0 < h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun b ↦ ∀ a, b ∈ wrong (F a) hh k i t

theorem forced_eq : forced (label F R hh k i t) = unavoidable F hh k i t := by
  ext b
  simp only [mem_forced,label,choices,eq_empty_iff_forall_notMem,mem_filter,mem_univ,
    true_and,not_not,unavoidable]

def minimum (F : Fin n → Policy m q) (hh : 0 < h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) :=
  charge (unavoidable F hh k i t) (want hh i t) (bans k t)

theorem paid_iff :
    paid (label F R hh k i t) (forced (label F R hh k i t)) ↔ minimum F hh k i t ≤ R := by
  rw [forced_eq,paid]
  exact trim_sum (fun b ↦ units (want hh i t b) (bans k t b)) _ R

theorem minimum_le (run : Replay.RealLog q hh k t) (F : Fin n → Policy m q) (x : Route m n)
    (i : Slot q) : minimum F hh k i t ≤ expense (mix F x) hh k i t := by
  apply RunBook.Repair.charge_mono
  rw [← missed_eq F 0 x run i,← forced_eq (R := 0)]
  exact forced_subset _ _

theorem attainable (pos : 0 < n) (run : Replay.RealLog q hh k t) :
    (∃ x : Route m n, expense (mix F x) hh k i t ≤ R) ↔ minimum F hh k i t ≤ R := by
  rw [← paid_iff,← volume_pos pos,← uniform_count,card_pos]
  simp only [Finset.Nonempty,draws,mem_filter,mem_univ,true_and,valid_iff run]

theorem exact_minimum (pos : 0 < n) (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) :
    (∃ (x : Route m n) (C : Script m q R),
      Covers ((RunBook.Repair.replace C (mix F x)).atLog t) hh k i t) ↔
        Online.Cuts.Full hh k i t ∧ minimum F hh k i t ≤ R := by
  simp only [exact_expense R _ run hit,exists_and_left,attainable pos run]

theorem minimum_local (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : TracePlan.LocalPeers i t) :
    minimum F hh k i t = (unavoidable F hh k i t).card :=
  RunBook.Repair.local_charge run hit vis _ _

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
