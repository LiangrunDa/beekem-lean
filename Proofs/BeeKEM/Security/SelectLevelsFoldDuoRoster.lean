module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoCandidates

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

theorem two_users (few : m ≤ 1) : Proximity.Two (User m) := by
  intro a b c ac bc
  simp only [User] at *
  omega

namespace Replay.RealLog

open TracePlan

variable {hh : 0 < h} {i : Slot q} {k : Nat} {t : Transcript (User m)}
    (run : RealLog q hh k t) (up : IsUpdate t.log (i.val+1))

include run

include up in
theorem members_people : members i t ⊆ people i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    exact TracePlan.members_people (Roster.aligned_derived D k (x,y) w B f) mem

include up in
theorem sees_ordered (order : Ordered i t) : SeesPeers i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have log := Roster.aligned_derived D k (x,y) w B f
    exact (sees_iff log mem).mpr (Proximity.of_batches ((ordered_iff log mem).mp order))

include up in
theorem sees_pair (few : (people i t).card ≤ 2) : SeesPeers i t := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have log := Roster.aligned_derived D k (x,y) w B f
    have authors := ProximityLog.derived D k (x,y) w B f
    let v := D.derivedFinal f B k w (x,y)
    exact (sees_iff log mem).mpr ((people_within log mem).pair authors v.honest
      (v.net.dag.event_subset v.closed mem) (v.net.dag.event_closed _) few)

include up in
theorem local_extra (vis : LocalPeers i t) : extra hh i t = ∅ :=
  Subset.antisymm ((run.extra_subset_candidates up).trans vis.empty.subset) (empty_subset _)

include up in
theorem local_roster (vis : LocalPeers i t) : chosen (required hh i t) = roster i t :=
  Subset.antisymm (sdiff_eq_empty_iff_subset.mp (run.local_extra up vis)) (run.roster_required up)

theorem local_full (hit : Screen.Accept k i.val t) (vis : LocalPeers i t) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ InitialClear k i t := by
  rw [run.full_roster hit,and_iff_left (extra_clear_empty (run.local_extra hit.2.2 vis))]

include up in
theorem peer_roster (vis : SeesPeers i t) : chosen (required hh i t) = roster i t :=
  run.local_roster up vis.localPeers

include up in
theorem peer_extra (vis : SeesPeers i t) : extra hh i t = ∅ :=
  run.local_extra up vis.localPeers

include up in
theorem peer_count (vis : SeesPeers i t) : TracePlan.count hh i t + 1 = (members i t).card := by
  rw [run.count_extra up,run.peer_extra up vis,card_empty,add_zero]

theorem peer_full (hit : Screen.Accept k i.val t) (vis : SeesPeers i t) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ InitialClear k i t :=
  run.local_full hit vis.localPeers

variable (few : m ≤ 1)
include few

theorem duo_sees (up : IsUpdate t.log (i.val+1)) : SeesPeers i t :=
  run.sees_pair up ((people_le i t).trans (Nat.succ_le_succ few))

theorem duo_roster (up : IsUpdate t.log (i.val+1)) :
    chosen (required hh i t) = roster i t :=
  run.peer_roster up (run.duo_sees few up)

theorem duo_extra (up : IsUpdate t.log (i.val+1)) : extra hh i t = ∅ :=
  run.peer_extra up (run.duo_sees few up)

theorem duo_count (up : IsUpdate t.log (i.val+1)) :
    TracePlan.count hh i t + 1 = (members i t).card :=
  run.peer_count up (run.duo_sees few up)

theorem duo_full (hit : Screen.Accept k i.val t) :
    (Evidence.byLog q h k t).optimal.keep i = h ↔ InitialClear k i t :=
  run.peer_full hit (run.duo_sees few hit.2.2)

end Replay.RealLog

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
