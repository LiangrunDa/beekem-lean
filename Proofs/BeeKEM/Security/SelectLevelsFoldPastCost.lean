module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPastOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Neighborhood (Coord)
open Online
open Subview (collect others children)
variable {a : Coord m q} {r : Slot q}

def oldEvents (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (Cuts.old hh i t).image (fun r ↦ r.val+1)

theorem old_card : (oldEvents hh i t).card = (Cuts.old hh i t).card :=
  card_image_of_injective _ fun _ _ eq ↦ Fin.ext (Nat.succ.inj eq)

theorem past_removal (no : ¬ SeesPeers i t) :
    ∃ j ∈ t.dag.past (i.val+1), ∃ b, leaves t j = some b := by
  by_contra absent
  apply no
  intro j hj u sent a ha lt _ _ change
  obtain ⟨d,hd,small,x,del⟩ := removed change ha lt
  exact (absent ⟨d,before_target hd (small.trans_le (Cone.le_event hj)),x,del⟩).elim

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem old_info (seen : j ∈ oldEvents hh i t) :
    j ∈ t.dag.past (i.val+1) ∧ joins t j = none ∧ leaves t j = none := by
  obtain ⟨r,on,rfl⟩ := mem_image.mp seen
  obtain ⟨past,used⟩ := old_past run up on
  obtain ⟨_,sent⟩ := (Cone.is_update run up (mem_insert_of_mem past)).mp used
  exact ⟨past,no_join sent,by rw [leaves,sent]⟩

theorem debit (free : s ⊆ t.dag.past (i.val+1)) (skip : ∀ j ∈ s, ∃ b, leaves t j = some b) :
    (people i t).card + (Cuts.old hh i t).card + s.card ≤
      (t.dag.past (i.val+1)).card+1 := by
  have sep : Disjoint (oldEvents hh i t) s := by
    refine disjoint_left.mpr fun j hj hs ↦ ?_
    obtain ⟨b,del⟩ := skip j hs
    rw [(old_info run up hj).2.2] at del
    contradiction
  have sub : oldEvents hh i t ∪ s ⊆ t.dag.past (i.val+1) :=
    union_subset (fun _ hj ↦ (old_info run up hj).1) free
  rw [Nat.add_assoc,← old_card,← card_union_of_disjoint sep]
  apply past_population run up sub
  intro j hj
  rcases mem_union.mp hj with old|del
  · exact (old_info run up old).2.1
  exact leave_no_join (skip j del).choose_spec

theorem within_past :
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card ≤ (t.dag.past (i.val+1)).card := by
  by_cases vis : SeesPeers i t
  · have bound := (Cuts.peer_coords run up vis).trans (card_le_card (run.members_people up))
    have size := past_population run up (empty_subset _) (by simp)
    omega
  obtain ⟨j,hj,b,del⟩ := past_removal vis
  have charged := debit run up (singleton_subset_iff.mpr hj)
    (fun a ha ↦ ⟨b,(mem_singleton.mp ha).symm ▸ del⟩)
  rw [card_singleton] at charged
  exact (Nat.add_le_add_right (card_le_card (initial_people run up)) _).trans
    (Nat.le_of_succ_le_succ charged)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
