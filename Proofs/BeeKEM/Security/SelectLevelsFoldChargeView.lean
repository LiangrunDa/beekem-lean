module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeZone

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Timing (counter)
open Turns (atSlot want bans needs)
open TracePlan (required)
open LeafChoice (exposed)

variable {hh : 0 < h} {k l r e : Nat} {i j : Slot q} {t : Transcript (User m)}
    {b c : User m} {s v : View}

theorem gap_view (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (gap : l ∈ gaps (want hh i t b) (bans k t b)) :
    ∃ s, Query.compromise b s ∈ t.log ∧
      prev (want hh i t b) (counter t.log s b) = l ∧ s ⊆ earlier i t := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp gap
  obtain ⟨bad,pos,lt⟩ := mem_filter.mp hr
  obtain ⟨s,leak,mark⟩ := Turns.mem_bans.mp bad
  have free := (Turns.outside_iff run.log).mp ((TracePlan.full_iff hh).mp full).2 b
  have eq := same_snapshot free leak pos mark
  refine ⟨s,leak,eq,?_⟩
  have high := pos.trans lt
  have last := roof_mem high
  have less : counter t.log s b < roof (want hh i t b) := by
    by_contra! le
    exact lt.not_ge (le_prev last le |>.trans (eq.le.trans prev_le))
  rcases Turns.mem_want.mp last with ⟨_,no⟩|⟨j,need,endRank⟩
  · exact (high.ne' no).elim
  have sub := snapshot_before run leak need.2 (less.trans_le endRank.le)
  have row := Cone.required_mem run hit.2.2 (a := j) (of_decide_eq_true need.1)
  exact fun _ mem ↦ before_of_before_at (sub mem) row

theorem tail_zone (run : Replay.RealLog q hh k t)
    (leak : Query.compromise b s ∈ t.log) (sub : s ⊆ earlier i t)
    (need : needs hh i t b j)
    (eq : prev (want hh i t b) (counter t.log s b) = atSlot t j b) :
    insert (j.val+1) ((Scan.personalEvents t.log s b).filter (j.val+1 < ·)) ⊆
      zone hh i t (b,atSlot t j b) := by
  have seen := (Turns.seen_iff run.log leak need.2).mpr (eq.ge.trans prev_le)
  intro u hu
  have both : u ∈ Scan.personalEvents t.log s b ∧ j.val+1 ≤ u := by
    rcases mem_insert.mp hu with rfl|mem
    · exact ⟨Scan.mem_personalEvents.mpr ⟨seen,.inr need.2⟩,le_rfl⟩
    exact ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2.le⟩
  obtain ⟨old,event⟩ := Scan.mem_personalEvents.mp both.1
  exact mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨sub old,event⟩,
    le_antisymm ((latest_le run leak old).trans eq.le) (at_most_latest need both.2)⟩

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
