module

public import Proofs.BeeKEM.Security.SelectLevelsHoldoutAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

variable {i j : Slot q} {hh : 0 < h} {k c r d : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {qs : List (Query (User m))}

theorem later_anti (le : r ≤ d) : later qs s x d ≤ later qs s x r := by
  rw [Scan.later_eq,Scan.later_eq]
  exact card_le_card fun _ mem ↦ mem_filter.mpr
    ⟨(mem_filter.mp mem).1,le.trans_lt (mem_filter.mp mem).2⟩

theorem after_last (le : lastAdd qs s x ≤ r) :
    issuedAfter qs s x r = later qs s x r := by
  apply le_antisymm _ Scan.later_le
  rw [Scan.later_eq,Scan.issuedAfter]
  apply card_le_card
  intro j hj
  obtain ⟨event,late⟩ := mem_filter.mp hj
  obtain ⟨seen,add | up⟩ := Scan.mem_personalEvents.mp event
  · exact (late.not_ge ((le_sup (f := id) (Scan.mem_added.mpr ⟨seen,add⟩)).trans le)).elim
  exact mem_filter.mpr ⟨mem_rotations.mpr ⟨seen,up⟩,late⟩

theorem from_rows (init : k ≤ later qs s x (lastAdd qs s x))
    (rows : ∀ e, 0 < e → e ≤ c → e ∈ s → Query.update x e ∈ qs → k ≤ issuedAfter qs s x e) :
    k ≤ later qs s x c := by
  induction c with
  | zero => exact init.trans (later_anti (Nat.zero_le _))
  | succ c ih =>
    by_cases le : c+1 ≤ lastAdd qs s x
    · exact init.trans (later_anti le)
    by_cases rot : c+1 ∈ Security.rotations qs s x
    · obtain ⟨seen,up⟩ := mem_rotations.mp rot
      rw [← after_last (not_le.mp le).le]
      exact rows _ (Nat.succ_pos _) le_rfl seen up
    refine (ih (fun e pos early ↦ rows e pos (early.trans (Nat.le_succ c)))).trans ?_
    rw [Scan.later_eq,Scan.later_eq]
    apply card_le_card
    intro j mem
    obtain ⟨inSet,lt⟩ := mem_filter.mp mem
    have ne : j ≠ c+1 := fun eq ↦ rot (eq ▸ inSet)
    exact mem_filter.mpr ⟨inSet,by omega⟩

theorem last_iff :
    k ≤ later qs s x (max c (lastAdd qs s x)) ↔
      k ≤ later qs s x (lastAdd qs s x) ∧
        ∀ e, 0 < e → e ≤ c → e ∈ s → Query.update x e ∈ qs → k ≤ issuedAfter qs s x e := by
  refine ⟨fun ok ↦ ⟨ok.trans (later_anti (le_max_right ..)),fun e _ le _ _ ↦ ?_⟩,?_⟩
  · exact (ok.trans (later_anti (le.trans (le_max_left ..)))).trans Scan.later_le
  rintro ⟨init,rows⟩
  rcases le_total c (lastAdd qs s x) with left|right
  · simpa only [max_eq_right left] using init
  rw [max_eq_left right]
  exact from_rows init rows

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PrefixClock
