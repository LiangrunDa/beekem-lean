module

public import Proofs.BeeKEM.Security.SelectLevelsPrefixClockSnapshot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

def Clear (k c : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    k ≤ later qs s x (max c (lastAdd qs s x))

theorem through_iff (hh : 0 < h) :
    (Profile.through m h i).leaves.OutsideWallet qs k ↔ Clear k (i.val+1) qs := by
  constructor
  · intro good x s leak
    obtain ⟨init,rows⟩ := good x s leak
    refine last_iff.mpr ⟨init rfl,?_⟩
    rintro (_|e) pos le seen up
    · exact (lt_irrefl _ pos).elim
    let j : Slot q := ⟨e,lt_of_le_of_lt (Nat.le_of_succ_le_succ le) i.isLt⟩
    have early : j ≤ i := Nat.le_of_succ_le_succ le
    exact rows j (by simp [Profile.leaves,Profile.through,early,hh]) seen up
  intro good x s leak
  obtain ⟨init,rows⟩ := last_iff.mp (good x s leak)
  refine ⟨fun _ ↦ init,fun j mark ↦ ?_⟩
  have le : j ≤ i := Profile.through_le (of_decide_eq_true mark)
  exact rows _ (Nat.succ_pos _) (Nat.succ_le_succ le)

theorem Clear.down (ok : Clear k c qs) (le : r ≤ k) (low : d ≤ c) : Clear r d qs :=
  fun x s leak ↦ le.trans ((ok x s leak).trans (later_anti (max_le_max_right _ low)))

theorem clear_iff : Clear k c qs ↔
    (∀ x s, Query.compromise x s ∈ qs → k ≤ later qs s x (lastAdd qs s x)) ∧
    (∀ x s, Query.compromise x s ∈ qs → k ≤ later qs s x c) := by
  constructor
  · exact fun ok ↦ ⟨fun x s leak ↦ (ok x s leak).trans (later_anti (le_max_right ..)),
      fun x s leak ↦ (ok x s leak).trans (later_anti (le_max_left ..))⟩
  rintro ⟨init,row⟩ x s leak
  rcases le_total c (lastAdd qs s x) with left|right
  · rw [max_eq_right left]
    exact init x s leak
  rw [max_eq_left right]
  exact row x s leak

theorem clear_of_received (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (done : Received i t) : Clear k (i.val+1) t.log :=
  (through_iff (by decide : 0 < 1)).mp
    ((done.timed k 1).outsideWallet log hit.1.1 hit.2.1 hit.2.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
