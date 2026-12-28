module

public import Proofs.BeeKEM.Security.SelectLevelsLeafAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open LeafChoice (price blocked)
open TracePlan (required recent chosen stale ReadyView Regular Unseen)

variable {t : Transcript (User m)} {i j : Slot q} {b : User m} {s : View}
    {k R : Nat} {hh : 0 < h}

def authors (i : Slot q) (t : Transcript (User m)) :=
  univ.filter fun b ↦ (TracePlan.personalRows i t b).Nonempty

theorem mem_authors : b ∈ authors i t ↔
    ∃ r ∈ t.dag.atEvent (i.val+1), Query.update b r ∈ t.log := by
  rw [authors,mem_filter,and_iff_right (mem_univ _)]
  simp only [Finset.Nonempty,TracePlan.mem_personalRows]

theorem initial_iff : Sum.inl b ∈ recent i t ↔ b ∉ authors i t := by
  rw [TracePlan.initial_recent,mem_authors]
  simp only [not_exists,not_and]

theorem recent_subset (i : Slot q) (t : Transcript (User m)) :
    (recent i t).toRight ⊆ ((authors i t).image (TracePlan.lastCoord i t)).toRight := by
  intro j mem
  obtain ⟨⟨b,up⟩,all⟩ := TracePlan.row_recent.mp (mem_toRight.mp mem)
  have last := all b up
  exact mem_toRight.mpr (mem_image.mpr
    ⟨b,mem_authors.mpr ⟨_,last.1,up⟩,TracePlan.last_row up last⟩)

theorem recent_bound (i : Slot q) (t : Transcript (User m)) :
    (recent i t).toRight.card ≤ (authors i t).card :=
  (card_le_card (recent_subset i t)).trans (card_toRight_le.trans card_image_le)

theorem mandatory_subset (hh : 0 < h) (up : IsUpdate t.log (i.val+1)) :
    (chosen (required hh i t)).toRight ⊆ (recent i t).toRight ∪ (stale hh i t).toRight := by
  intro j mem
  by_cases old : Sum.inr j ∈ stale hh i t
  · exact mem_union_right _ (mem_toRight.mpr old)
  exact mem_union_left _ (mem_toRight.mpr
    (TracePlan.recent_of_not_stale up (TracePlan.mem_chosen.mp (mem_toRight.mp mem)) old))

theorem mandatory_bound (hh : 0 < h) (up : IsUpdate t.log (i.val+1)) :
    (chosen (required hh i t)).toRight.card ≤ (authors i t).card + (stale hh i t).toRight.card :=
  ((card_le_card (mandatory_subset hh up)).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (recent_bound i t) _)

theorem price_authors (hh : 0 < h) (hit : Screen.Accept k i.val t) :
    price hh k i t + 1 ≤ (blocked k t).card + (authors i t).card + (stale hh i t).toRight.card := by
  rw [Nat.add_assoc]
  exact (LeafChoice.price_chosen hh).trans (Nat.add_le_add_left (mandatory_bound hh hit.2.2) _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Participation
