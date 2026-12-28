module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

theorem other_update (no : ¬ SeesPeers i t) :
    ∃ j ∈ t.dag.past (i.val+1), ∃ b, Roster.eventAt t.log j = some (.update b) := by
  by_contra absent
  apply no
  intro j hj u sent a ha lt _ _ _
  rcases mem_insert.mp hj with rfl|old
  · exact before_target ha lt
  exact (absent ⟨j,old,u,sent⟩).elim

theorem count_del (seen : j ∈ s) (del : leaves t j = some b) :
    (invitations t s).card+1 ≤ (changesAt t s).card := by
  have notAdded : j ∉ invitations t s := by
    intro yes
    obtain ⟨_,_,add⟩ := invited.mp yes
    rw [leave_no_join del] at add
    contradiction
  rw [← card_insert_of_notMem notAdded]
  exact card_le_card (insert_subset (mem_union_right _ (removed_at.mpr ⟨seen,b,del⟩))
    subset_union_left)

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem thin_adds (few : thin i t (t.dag.atEvent (i.val+1))) : adds i t ≤ 3 := by
  unfold adds
  rcases few with one|two|three
  · exact one.trans (by decide)
  · exact (card_le_card (show invitations t _ ⊆ changesAt t (t.dag.atEvent (i.val+1))
      from subset_union_left)).trans (two.trans (by decide))
  obtain ⟨_,sent⟩ := (Cone.is_update run up (mem_insert_self ..)).mp up
  apply le_trans _ three
  apply card_le_card
  intro j hj
  have on : j ∈ changesAt t (t.dag.atEvent (i.val+1)) := mem_union_left _ hj
  refine mem_erase.mpr ⟨?_,change_in on⟩
  rintro rfl
  exact update_out sent on

theorem thin_peers (few : thin i t (t.dag.atEvent (i.val+1))) : SeesPeers i t := by
  by_contra no
  have ids := (peer_gap run up no).1.trans (people_adds i t)
  obtain ⟨d,hd,x,del⟩ := past_removal no
  have charge := count_del (s := t.dag.atEvent (i.val+1)) (mem_insert_of_mem hd) del
  obtain ⟨j,hj,_,sent⟩ := other_update no
  obtain ⟨_,top⟩ := (Cone.is_update run up (mem_insert_self ..)).mp up
  have room := other_count (s := t.dag.atEvent (i.val+1))
    (mem_insert_of_mem hj) (t.dag.ranked hj).ne sent top
  unfold adds at ids
  unfold thin at few
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
