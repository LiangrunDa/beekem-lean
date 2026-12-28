module

public import Proofs.BeeKEM.Security.SelectLevelsLeafBlocked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

open TracePlan (chosen mem_chosen members roster address coordinate Regular Unseen)

def rotatedMembers (i : Slot q) (t : Transcript (User m)) :=
  (members i t).filter fun b ↦ TracePlan.address i t b ≠ .inl b

def others (i : Slot q) (t : Transcript (User m)) :=
  exposed t \ members i t

theorem changed_subset (i : Slot q) (t : Transcript (User m)) :
    (roster i t).toRight ⊆ ((rotatedMembers i t).image (TracePlan.address i t)).toRight := by
  intro j mem
  obtain ⟨b,hb,atJ⟩ := mem_image.mp (mem_toRight.mp mem)
  exact mem_toRight.mpr (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,by simp [atJ]⟩,atJ⟩)

theorem changed_bound (i : Slot q) (t : Transcript (User m)) :
    (roster i t).toRight.card ≤ (rotatedMembers i t).card :=
  (card_le_card (changed_subset i t)).trans (card_toRight_le.trans card_image_le)

theorem self_row (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    i ∈ (chosen (required hh i t)).toRight := by
  apply mem_toRight.mpr
  apply mem_chosen.mpr
  exact decide_eq_true (show 0 < (required hh i t).keep i by rw [TracePlan.required_deep]; exact hh)

theorem blocked_or_changed (hh : 0 < h)
    (sub : roster i t ⊆ chosen (required hh i t))
    (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    blocked k t ⊆ rotatedMembers i t ∪ others i t := by
  intro b mem
  by_cases live : b ∈ members i t
  · refine mem_union_left _ (mem_filter.mpr ⟨live,?_⟩)
    intro eq
    have hit : Sum.inl b ∈ roster i t := mem_image.mpr ⟨b,live,eq⟩
    have on := (mandatory_valid hh top).1 b (mem_chosen.mp (sub hit))
    exact Bool.noConfusion (on.symm.trans (mem_blocked.mp mem))
  exact mem_union_right _ (mem_sdiff.mpr ⟨blocked_subset k t mem,live⟩)

theorem price_chosen (hh : 0 < h) :
    price hh k i t + 1 ≤ (blocked k t).card + (chosen (required hh i t)).toRight.card := by
  have le := Nat.add_le_add_right (price_bound (k := k) (i := i) (t := t) hh) 1
  rw [Nat.add_assoc,card_erase_add_one (self_row hh i t)] at le
  exact le

theorem price_roster (hh : 0 < h)
    (same : chosen (required hh i t) = roster i t) :
    price hh k i t + 1 ≤ (blocked k t).card + (rotatedMembers i t).card := by
  have le := price_chosen (k := k) (i := i) (t := t) hh
  rw [same] at le
  exact le.trans (Nat.add_le_add_left (changed_bound i t) _)

theorem price_exposed (hh : 0 < h) (same : chosen (required hh i t) = roster i t) :
    price hh k i t + 1 ≤ (exposed t).card + (rotatedMembers i t).card :=
  (price_roster hh same).trans (Nat.add_le_add_right (card_le_card (blocked_subset k t)) _)

theorem price_rotations (hh : 0 < h) (same : chosen (required hh i t) = roster i t)
    (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    price hh k i t + 1 ≤ 2 * (rotatedMembers i t).card + (others i t).card := by
  have le := price_roster (k := k) hh same
  have sub := (card_le_card (blocked_or_changed hh same.symm.subset top)).trans (card_union_le _ _)
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
