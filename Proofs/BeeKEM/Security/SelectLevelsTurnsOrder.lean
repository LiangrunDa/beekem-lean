module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsTable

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

theorem after_eq {e : Nat} (ord : InOrder t.log s b)
    (seen : e ∈ s) (rot : Query.update b e ∈ t.log) :
    Scan.issuedAfter t.log s b e = Scan.later t.log s b e := by
  apply le_antisymm _ Scan.later_le
  rw [Scan.issuedAfter,Scan.later_eq]
  apply card_le_card
  intro l mem
  obtain ⟨live,lt⟩ := mem_filter.mp mem
  obtain ⟨inside,⟨a,add⟩|up⟩ := Scan.mem_personalEvents.mp live
  · exact (lt.asymm (ord _ seen rot _ inside a add)).elim
  exact mem_filter.mpr ⟨mem_rotations.mpr ⟨inside,up⟩,lt⟩

theorem tail_min (ord : InOrder t.log s b) :
    (tailRows k t s b).card = min k (counter t.log s b) := by
  refine le_antisymm (le_min (tail_bound ..) (tail_le ..)) ?_
  by_cases le : k ≤ (tailRows k t s b).card
  · exact (min_le_left ..).trans le
  have lt := not_le.mp le
  have full : Security.rotations t.log s b ⊆ tailRows k t s b := by
    by_contra bad
    let rest := Security.rotations t.log s b \ tailRows k t s b
    have live : rest.Nonempty := sdiff_nonempty.mpr bad
    let e := rest.max' live
    obtain ⟨mem,miss⟩ := mem_sdiff.mp (show e ∈ rest from max'_mem rest live)
    obtain ⟨seen,rot⟩ := mem_rotations.mp mem
    apply miss
    refine mem_tail.mpr ⟨seen,rot,?_⟩
    rw [after_eq ord seen rot,Scan.later_eq]
    apply lt_of_le_of_lt _ lt
    apply card_le_card
    intro u hu
    obtain ⟨inSet,after⟩ := mem_filter.mp hu
    exact Classical.byContradiction fun out ↦ after.not_ge (le_max' rest u (mem_sdiff.mpr ⟨inSet,out⟩))
  rw [Timing.counter_eq]
  exact (min_le_right ..).trans (card_le_card full)

theorem ordered_segment (log : EntryLog t.dag t.log) (leak : Query.compromise b s ∈ t.log)
    (ord : InOrder t.log s b) :
    r ∈ segment k t s b ↔ r ≤ counter t.log s b ∧ counter t.log s b < r+k := by
  rcases Nat.eq_zero_or_pos r with rfl|pos
  · rw [zero_segment,restart_zero log leak ord]
    omega
  rw [positive_segment pos,tail_min ord,mem_Ioc]
  omega

def ordered (t : Transcript (User m)) :=
  ∀ b s, Query.compromise b s ∈ t.log → InOrder t.log s b

theorem of_once (log : EntryLog t.dag t.log) (once : TracePlan.SingleEntry t) : ordered t :=
  fun b _ leak ↦ ((once b).joined_first log).in_order (log.toActual.positive _ _ leak)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
