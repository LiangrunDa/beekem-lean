module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeView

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

theorem positive_zone (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (job : l ∈ jobs (want hh i t b) (bans k t b))
    (pos : 0 < l) : k+1 ≤ (zone hh i t (b,l)).card := by
  have gap : l ∈ gaps (want hh i t b) (bans k t b) :=
    mem_image.mpr ((job_cases job).resolve_right fun eq ↦ pos.ne' eq.1)
  obtain ⟨s,leak,eq,sub⟩ := gap_view run hit full gap
  rcases Turns.mem_want.mp (positive_job job pos).1 with ⟨_,rfl⟩|⟨j,need,rfl⟩
  · exact (lt_irrefl _ pos).elim
  have seen := (Turns.seen_iff run.log leak need.2).mpr (eq.ge.trans prev_le)
  have safe := ((TracePlan.full_iff hh).mp full).2 b s leak
  have late := safe.2 j need.1 seen need.2
  have bound := card_le_card (tail_zone run leak sub need eq)
  rw [card_insert_of_notMem (by simp)] at bound
  exact (Nat.succ_le_succ late).trans bound

theorem initial_zone (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : Online.Cuts.Full hh k i t) (gap : 0 ∈ gaps (want hh i t b) (bans k t b))
    (on : (required hh i t).initial b = true) : k ≤ (zone hh i t (b,0)).card := by
  obtain ⟨s,leak,eq,sub⟩ := gap_view run hit full gap
  have late := (((TracePlan.full_iff hh).mp full).2 b s leak).1 on
  refine (late.trans Scan.later_le).trans (card_le_card ?_)
  intro u mem
  obtain ⟨old,event⟩ := Scan.mem_personalEvents.mp (mem_filter.mp mem).1
  exact mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨sub old,event⟩,
    Nat.eq_zero_of_le_zero ((latest_le run leak old).trans eq.le)⟩

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
