module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSplitBillBase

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

open Neighborhood (Sub)
open Online

variable {A : Finset (User m)} {L : Nat}

def retained (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (counters (front i ∅) k t).card

theorem retained_mono (le : i ≤ j) : retained k i t ≤ retained k j t :=
  card_le_card (image_mono (fun p : User m × View ↦ (p.1,counter t.log p.2 p.1))
    (report_mono (rows_le le)))

theorem retained_le : retained k i t ≤ shortCount k i t :=
  card_le_card (image_mono (fun p : User m × View ↦ (p.1,counter t.log p.2 p.1))
    (report_mono front_le))

theorem retained_zero (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    retained k i t = 0 ↔ Cuts.held k i t = ∅ := by
  rw [retained,counters,card_eq_zero,image_eq_empty,no_report run,front_mask,Cuts.free_iff]
  simp [Cuts.target_permitted run hit,disjoint_left,eq_empty_iff_forall_notMem]

theorem rowBill_retained (full : Cuts.Full hh k i t) (run : Replay.RealLog q hh k t) :
    rowBill hh k i t ≤ retained k i t := price_counters _ full run

theorem touches_rows (run : Replay.RealLog q hh k t) (leak : Query.compromise b s ∈ t.log) :
    touches (front i ∅) k t b s ↔ ∃ j : Slot q, j ≤ i ∧
      j.val+1 ∈ s ∧ Query.update b (j.val+1) ∈ t.log ∧
      Scan.issuedAfter t.log s b (j.val+1) < k := by
  rw [← not_iff_not,none_iff run leak]
  simp [front]

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem missed_target (leak : Query.compromise b s ∈ t.log)
    (retain : touches (front i ∅) k t b s) : i.val+1 ∉ s := by
  intro received
  obtain ⟨j,le,seen,up,low⟩ := (touches_rows run leak).mp retain
  have log := run.log.toActual
  obtain ⟨_,_,asked⟩ := hit.2.1
  apply low.not_ge
  refine le_trans ?_ Scan.later_le
  rw [Scan.later_eq]
  exact Archive.count_seen hit.1.1 asked hit.2.2 leak (log.closed b s leak)
    (log.order b s leak _ seen up) received (fun past ↦
      (Nat.succ_le_succ (show j.val ≤ i.val from le)).not_gt (t.dag.ranked past))

theorem report_iff :
    (b,s) ∈ reports (front i ∅) k t ↔ Query.compromise b s ∈ t.log ∧
      i.val+1 ∉ s ∧ ∃ j : Slot q, j < i ∧ Sum.inr j ∈ Exposure.wallet q k t b s := by
  rw [mem_reports]
  refine and_congr_right fun leak ↦ ?_
  constructor
  · intro yes
    have no := missed_target run hit leak yes
    obtain ⟨j,le,seen,up,low⟩ := (touches_rows run leak).mp yes
    exact ⟨no,j,lt_of_le_of_ne le (by rintro rfl; exact no seen),
      Exposure.row_mem.mpr ⟨seen,up,low⟩⟩
  rintro ⟨_,j,lt,old⟩
  exact (touches_rows run leak).mpr ⟨j,lt.le,Exposure.row_mem.mp old⟩

theorem zero_of_seen (seen : ∀ b s, Query.compromise b s ∈ t.log → i.val+1 ∈ s) :
    retained k i t = 0 := by
  rw [retained,counters,card_eq_zero,image_eq_empty]
  apply eq_empty_of_forall_notMem
  rintro ⟨b,s⟩ mem
  obtain ⟨leak,no,_⟩ := (report_iff run hit).mp mem
  exact no (seen b s leak)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
