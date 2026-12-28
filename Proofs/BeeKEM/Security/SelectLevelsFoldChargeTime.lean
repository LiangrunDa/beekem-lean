module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumScattered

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

theorem timeline (run : Replay.RealLog q hh k t) : Timing.Timeline t.dag t.log := by
  cases run with
  | mk K f g x y w A _ _ _ =>
    exact (Timing.real_log_derived (generate m q h hh K f) k (x,y) w A g).time

theorem snapshot_before (run : Replay.RealLog q hh k t)
    (leak : Query.compromise b s ∈ t.log) (rot : Query.update b (j.val+1) ∈ t.log)
    (later : counter t.log s b < atSlot t j b) : s ⊆ t.dag.past (j.val+1) := by
  obtain ⟨a,d,u,cut⟩ := (timeline run).locate leak
  have unseen := mt (Turns.seen_iff run.log leak rot).mp later.not_ge
  have sent := (cut.after_iff (Nat.succ_pos _) rot).mpr
    (not_lt.mp (mt (cut.seen_iff (Nat.succ_pos _) rot).mpr unseen))
  exact (cut.later _ _ sent (Nat.succ_pos _)).2 rfl

theorem unique_personal (run : Replay.RealLog q hh k t) (pos : 0 < e)
    (one : e ∈ Scan.personalEvents t.log s b) (two : e ∈ Scan.personalEvents t.log v c) :
    b = c := by
  cases run with
  | mk K f g x y w A _ _ _ =>
    have records := (Roster.aligned_derived (generate m q h hh K f) k (x,y) w A g).records e pos
    rcases (Scan.mem_personalEvents.mp one).2 with ⟨a,add⟩|rot <;>
      rcases (Scan.mem_personalEvents.mp two).2 with ⟨d,invite⟩|update
    · exact (Roster.Event.add.inj (((records _).mp (Roster.add_log.mpr add)).2.symm.trans
        ((records _).mp (Roster.add_log.mpr invite)).2)).2
    · cases ((records _).mp (Roster.add_log.mpr add)).2.symm.trans
        ((records _).mp (Roster.update_log.mpr update)).2
    · cases ((records _).mp (Roster.update_log.mpr rot)).2.symm.trans
        ((records _).mp (Roster.add_log.mpr invite)).2
    · exact Roster.Event.update.inj (((records _).mp (Roster.update_log.mpr rot)).2.symm.trans
        ((records _).mp (Roster.update_log.mpr update)).2)

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
