module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixBillMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

open Online

def latest (q k : Nat) (t : Transcript (User m)) (i : Slot q) :=
  Screen.Accept k i.val t ∧ ∀ j : Slot q, Screen.Accept k j.val t → j ≤ i

theorem get_latest (hit : Screen.Accept k i.val t) :
    ∃ j : Slot q, latest q k t j ∧ i ≤ j := by
  classical
  let A := univ.filter fun j : Slot q ↦ Screen.Accept k j.val t
  have mem : i ∈ A := mem_filter.mpr ⟨mem_univ _,hit⟩
  have ne : A.Nonempty := ⟨i,mem⟩
  exact ⟨A.max' ne,⟨(mem_filter.mp (A.max'_mem ne)).2,
    fun j yes ↦ A.le_max' j (mem_filter.mpr ⟨mem_univ _,yes⟩)⟩,A.le_max' i mem⟩

def shortCount (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (counters (through m i) k t).card

theorem short_mono (le : i ≤ j) : shortCount k i t ≤ shortCount k j t :=
  card_le_card (image_mono (fun p : User m × View ↦ (p.1,counter t.log p.2 p.1))
    (report_mono (through_le.mpr le)))

theorem short_le : shortCount k i t ≤ (Exposure.reports t).card :=
  counters_reports.trans (card_le_card (filter_subset ..))

theorem latest_count {d : Nat} :
    (∃ i : Slot q, Screen.Accept k i.val t ∧ d < shortCount k i t) ↔
      ∃ i : Slot q, latest q k t i ∧ d < shortCount k i t := by
  constructor
  · rintro ⟨i,hit,big⟩
    obtain ⟨j,last,le⟩ := get_latest hit
    exact ⟨j,last,big.trans_le (short_mono le)⟩
  exact fun ⟨i,last,big⟩ ↦ ⟨i,last.1,big⟩

theorem short_zero (run : Replay.RealLog q hh k t) :
    shortCount k i t = 0 ↔ PrefixClock.Clear k (i.val+1) t.log := by
  rw [shortCount,counters,card_eq_zero,image_eq_empty,no_report run,
    ← PrefixClock.through_iff (by decide : 0 < 1)]
  rw [← PrefixClock.mask_eq]
  rfl

theorem zero_edits (run : Replay.RealLog q hh k t) (none : shortCount k i t = 0) :
    Cuts.edits hh k i t = 0 := by
  rw [shortCount,counters,card_eq_zero,image_eq_empty,no_report run] at none
  have eq : through m i = Cuts.mask i univ univ := by
    have yes : (fun j : Slot q ↦ decide (j ≤ i)) =
        fun j ↦ decide (j = i ∨ j < i ∧ j ∈ (univ : Finset (Slot q))) := by
      funext j
      simp [le_iff_eq_or_lt]
    unfold through Cuts.mask
    rw [yes]
    simp
  rw [eq,Cuts.free_iff] at none
  have left : LeafChoice.blocked k t = ∅ :=
    eq_empty_of_forall_notMem fun b ↦ disjoint_left.mp none.1 (mem_univ b)
  have right : Cuts.held k i t = ∅ :=
    eq_empty_of_forall_notMem fun j ↦ disjoint_left.mp none.2.2 (mem_univ j)
  simp [Cuts.edits,left,right]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
