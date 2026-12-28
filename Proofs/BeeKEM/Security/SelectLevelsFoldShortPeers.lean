module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortPeople

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

theorem removed (change : changed t s j d) (old : d ∈ s) (lt : d < j) :
    ∃ a ∈ s, a < j ∧ ∃ y, leaves t a = some y := by
  rcases change with yes|⟨a,ha,_,small,y,_,del⟩
  · exact ⟨d,old,lt,yes⟩
  exact ⟨a,ha,small,y,del⟩

theorem before_target (hj : j ∈ t.dag.atEvent (i.val+1)) (lt : j < i.val+1) :
    j ∈ t.dag.past (i.val+1) := (mem_insert.mp hj).resolve_left lt.ne

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem peer_gap (no : ¬ SeesPeers i t) :
    3 ≤ (people i t).card ∧ (people i t).card+2 ≤ i.val+1 := by
  refine ⟨lt_of_not_ge fun few ↦ no (run.sees_pair up few),?_⟩
  by_contra fail
  apply no
  intro j hj u sent a ha lt _ _ change
  rcases mem_insert.mp hj with rfl|past
  · exact before_target ha lt
  obtain ⟨d,hd,small,y,del⟩ := removed change ha lt
  have free : ({j,d} : View) ⊆ t.dag.past (i.val+1) :=
    insert_subset past (singleton_subset_iff.mpr
      (before_target hd (small.trans (t.dag.ranked past))))
  have used := population run up free (by
    intro l hl
    rw [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact no_join sent
    exact leave_no_join del)
  rw [card_pair small.ne'] at used
  exact (fail used).elim

theorem peer_short (early : i.val ≤ 3) : SeesPeers i t := by
  by_contra no
  obtain ⟨low,high⟩ := peer_gap run up no
  omega

omit up in
theorem peer_at_most_seven (hit : Screen.Accept k i.val t) (leak : Query.compromise b s ∈ t.log)
    (few : q ≤ 6) : SeesPeers i t := by
  have room := with_snapshot run hit leak
  exact peer_short run hit.2.2 (by omega)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
