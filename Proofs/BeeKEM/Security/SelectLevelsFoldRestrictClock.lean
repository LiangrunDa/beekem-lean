module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRestrictReports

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

open Scan (lastAdd later issuedAfter)
open PrefixClock (cut Early Excess)

def through (m : Nat) (i : Slot q) : Mask m q :=
  ⟨fun _ ↦ true,fun j ↦ decide (j ≤ i)⟩

theorem none_iff (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log) :
    ¬touches M k t b s ↔
      (M.initial b = true → k ≤ later t.log s b (lastAdd t.log s b)) ∧
      ∀ j, M.row j = true → j.val+1 ∈ s → Query.update b (j.val+1) ∈ t.log →
        k ≤ issuedAfter t.log s b (j.val+1) := by
  constructor
  · intro no
    constructor
    · intro take
      exact le_of_not_gt fun low ↦ no ⟨0,mem_inter.mpr
        ⟨Turns.zero_segment.mpr (Turns.initial_iff.mp low),mem_demand.mpr (.inl ⟨take,rfl⟩)⟩⟩
    intro j take seen up
    exact le_of_not_gt fun low ↦ no ⟨_,mem_inter.mpr
      ⟨(Turns.at_segment run.log leak up).mpr ⟨seen,low⟩,
        mem_demand.mpr (.inr ⟨j,take,up,rfl⟩)⟩⟩
  rintro ⟨init,rows⟩ ⟨r,mem⟩
  obtain ⟨ban,on⟩ := mem_inter.mp mem
  rcases mem_demand.mp on with ⟨take,rfl⟩|⟨j,take,up,rfl⟩
  · exact (Turns.initial_iff.mpr (Turns.zero_segment.mp ban)).not_ge (init take)
  obtain ⟨seen,low⟩ := (Turns.at_segment run.log leak up).mp ban
  exact low.not_ge (rows j take seen up)

theorem through_iff (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log) :
    touches (through m i) k t b s ↔ later t.log s b (cut t i b s) < k := by
  rw [← not_le,← not_iff_not,not_not,none_iff run leak,cut,PrefixClock.last_iff]
  constructor
  · rintro ⟨init,rows⟩
    refine ⟨init rfl,?_⟩
    rintro (_|e) pos le seen up
    · exact (lt_irrefl _ pos).elim
    let j : Slot q := ⟨e,lt_of_le_of_lt (Nat.le_of_succ_le_succ le) i.isLt⟩
    exact rows j (decide_eq_true (show j ≤ i from Nat.le_of_succ_le_succ le)) seen up
  rintro ⟨init,rows⟩
  exact ⟨fun _ ↦ init,fun j mark ↦
    rows _ (Nat.succ_pos _) (Nat.succ_le_succ (of_decide_eq_true mark))⟩

theorem through_reasons (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (pos : 0 < k) (leak : Query.compromise b s ∈ t.log) :
    touches (through m i) k t b s ↔ Early i t b s ∨ Excess k i t b s := by
  rw [through_iff run leak,← not_le,PrefixClock.enough_iff run.log hit pos leak,Excess]
  by_cases h : Early i t b s <;> simp [h]

theorem through_needed (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    Neighborhood.Sub (required hh i t).leaves (through m i) := by
  have same : through m i = Online.Cuts.mask i univ univ := by
    have eq : (fun j : Slot q ↦ decide (j ≤ i)) =
        fun j ↦ decide (j = i ∨ j < i ∧ j ∈ (univ : Finset (Slot q))) := by
      funext j
      simp [le_iff_eq_or_lt]
    unfold through Online.Cuts.mask
    rw [eq]
    simp
  rw [same,Online.Cuts.contains_iff run up]
  exact ⟨subset_univ _,subset_univ _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
