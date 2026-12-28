module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterWire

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

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

open TracePlan (people mem_chosen)

theorem sender (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (here : j.val+1 ∈ t.dag.atEvent (i.val+1))
    (sent : Query.update b (j.val+1) ∈ t.log) : b ∈ people i t := by
  obtain ⟨_,v,log,_,_⟩ := Accounting.sample run up
  obtain ⟨x,issue⟩ := up
  obtain ⟨mem,_,_⟩ := update_of_log log (Nat.succ_pos _) issue
  obtain ⟨_,_,act⟩ := update_of_log log (Nat.succ_pos _) sent
  rw [← log.graph] at here
  have on := (TracePlan.people_within log mem).author v.honest
    (v.net.dag.event_subset v.closed mem) (v.net.dag.event_closed _) here
  rwa [act] at on

theorem need_people (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (mem : r ∈ want hh i t b) : b ∈ people i t := by
  rcases mem_demand.mp mem with ⟨need,_⟩|⟨j,need,sent,_⟩
  · exact Accounting.initial_people run up (mem_toLeft.mpr (mem_chosen.mpr need))
  have seen := Accounting.necessary_origin (a := .inr j) run up (mem_chosen.mpr need)
  exact sender run up seen.1 sent

theorem positive (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    {a : Addr m q} (yes : request hh k i t a true) : a.1 ∈ people i t :=
  need_people run hit.2.2 (r := a.2.val) yes

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
