module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReceiptBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online
open Scan (lastAdd later personalEvents)
open LeafChoice (blocked exposed)
open RunBook.Restriction (retained latest)

variable {m q h k r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b a : User m}

open RunBook.Restriction (through touches front)

def met (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b s, Query.compromise b s ∈ t.log →
    later t.log s b (PrefixClock.cut t i b s) < k → i.val+1 ∈ s

theorem delivered.met (all : delivered i t) : met k i t :=
  fun b s leak _ ↦ all b s leak

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem all_budget (all : delivered i t) :
    i.val+2 + (exposed t).card*(k+1) + (blocked k t).card ≤ q := by
  have bound := budget run hit _ _ (LeafChoice.blocked_subset k t)
    (fun b yes ↦ by
      obtain ⟨s,leak⟩ := LeafChoice.mem_exposed.mp yes
      exact ⟨s,leak,all b s leak⟩)
    (fun b yes ↦ by
      obtain ⟨s,leak,low⟩ := blocked_iff.mp yes
      exact ⟨s,leak,all b s leak,low⟩)
  rw [Nat.mul_add,Nat.mul_one]
  have low := read_budget hit
  omega

omit hit in
theorem received (good : met k i t) (leak : Query.compromise b s ∈ t.log)
    (bad : stale k t b s) : i.val+1 ∈ s := by
  refine good b s leak ((RunBook.Restriction.through_iff run leak).mp ?_)
  exact of_not_not fun no ↦ bad.not_ge
    (((RunBook.Restriction.none_iff run leak).mp no).1 rfl)

theorem blocked_budget (good : met k i t) :
    i.val+2 + (blocked k t).card*(k+2) ≤ q := by
  have witness : ∀ b ∈ blocked k t, ∃ s, Query.compromise b s ∈ t.log ∧
      i.val+1 ∈ s ∧ stale k t b s := by
    intro b yes
    obtain ⟨s,leak,low⟩ := blocked_iff.mp yes
    exact ⟨s,leak,received run good leak low,low⟩
  have bound := budget run hit _ _ (Subset.refl _) (fun b yes ↦ by
    obtain ⟨s,leak,seen,_⟩ := witness b yes
    exact ⟨s,leak,seen⟩) witness
  have low := read_budget hit
  have le := card_le_card (LeafChoice.blocked_subset k t)
  rw [Nat.mul_add,Nat.mul_two]
  omega

theorem met_zero (good : met k i t) : retained k i t = 0 := by
  rw [retained,RunBook.Restriction.counters,card_eq_zero,image_eq_empty]
  apply eq_empty_of_forall_notMem
  rintro ⟨b,s⟩ mem
  obtain ⟨leak,bad⟩ := RunBook.Restriction.mem_reports.mp mem
  have all := RunBook.Restriction.report_mono RunBook.Restriction.front_le mem
  exact RunBook.Restriction.missed_target run hit leak bad
    (good b s leak ((RunBook.Restriction.through_iff run leak).mp
      (RunBook.Restriction.mem_reports.mp all).2))

theorem rows_empty (le : j ≤ i) (early : Screen.Accept k j.val t) (good : met k i t) :
    Cuts.held k j t = ∅ :=
  (RunBook.Restriction.retained_zero run early).mp (Nat.eq_zero_of_le_zero
    ((RunBook.Restriction.retained_mono le).trans (met_zero run hit good).le))

theorem edits (le : j ≤ i) (early : Screen.Accept k j.val t) (good : met k i t)
    (size : q < i.val+2 + (r+1)*(k+2)) :
    Cuts.edits hh k j t ≤ r := by
  have low : (blocked k t).card ≤ r := by
    apply Nat.le_of_not_gt
    intro large
    exact size.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ large) _).trans
      (blocked_budget run hit good))
  rw [Cuts.edits,rows_empty run hit le early good,card_empty,_root_.min_zero,Nat.add_zero]
  exact (min_le_right _ _).trans low

def again (hh : 0 < h) (k : Nat) (j i : Slot q) (t : Transcript (User m)) :=
  ∃ b ∈ Cuts.initial hh j t, ∃ s, Query.compromise b s ∈ t.log ∧ i.val+1 ∈ s ∧
    stale k t b s ∧ ∃ e ∈ s, i.val+1 < e ∧ Query.update b e ∈ t.log ∧
      ∃ l ∈ s, e < l ∧ ∃ a, Query.add a b l ∈ t.log

theorem denied_iff (le : j ≤ i) (early : Screen.Accept k j.val t) (good : met k i t) :
    ¬ Cuts.Full hh k j t ↔ again hh k j i t := by
  rw [Cuts.full_iff run early,rows_empty run hit le early good,
    and_iff_left (disjoint_empty_right _),not_disjoint_iff]
  constructor
  · rintro ⟨b,hb,bad⟩
    obtain ⟨s,leak,low⟩ := blocked_iff.mp bad
    have seen := received run good leak low
    exact ⟨b,hb,s,leak,seen,low,returned run hit leak seen low⟩
  rintro ⟨b,hb,s,leak,_,low,_⟩
  exact ⟨b,hb,blocked_iff.mpr ⟨s,leak,low⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting.Receipt
