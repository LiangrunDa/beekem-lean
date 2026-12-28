module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampRank

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

theorem no_self (i : Slot q) (t : Transcript (User m)) (x : User m) :
    ¬ Alert i t (i.val+1) x := by
  rintro ⟨_,_,_,_,_,j,mem,lt,_,_,_,_,out⟩
  exact out ((mem_insert.mp mem).resolve_left lt.ne)

noncomputable def look (i : Slot q) (t : Transcript (User m)) (x : User m) :
    Finset (Coord m q) := by
  classical
  exact (((roster i t).toRight.erase i).filter fun j ↦ Alert i t (j.val+1) x).image
    fun j ↦ atSend q t (j.val+1,x)

theorem mem_look : a ∈ look i t x ↔
    ∃ j, Sum.inr j ∈ roster i t ∧ Alert i t (j.val+1) x ∧ atSend q t (j.val+1,x) = a := by
  classical
  rw [look,mem_image]
  constructor
  · rintro ⟨j,mem,eq⟩
    obtain ⟨row,hit⟩ := mem_filter.mp mem
    exact ⟨j,mem_toRight.mp (mem_erase.mp row).2,hit,eq⟩
  rintro ⟨j,on,hit,eq⟩
  have ne : j ≠ i := by
    rintro rfl
    exact no_self _ _ _ hit
  exact ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_toRight.mpr on⟩,hit⟩,eq⟩

theorem look_sub : look i t x ⊆ reached i t := by
  intro a ha
  obtain ⟨j,on,hit,eq⟩ := mem_look.mp ha
  by_cases now : a ∈ roster i t
  · exact roster_sub now
  exact mem_reached.mpr (.step (.start on) ⟨j,rfl,⟨x,hit,eq⟩,now⟩)

theorem look_card :
    (look i t x).card ≤ ((roster i t).toRight.erase i).card := by
  classical
  rw [look]
  exact card_image_le.trans (card_filter_le ..)

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (vis : ∀ y, y ≠ x → SeesMember i t y)
include run up vis

theorem Step.ends (edge : Step i t a b) : owner t a ≠ some x ∧ owner t b = some x := by
  obtain ⟨_,u,y,au,by',ne,hit,_⟩ := edge.data run up
  have eq : y = x := by
    by_contra diff
    exact sees_member_alert.mp (vis y diff) _ hit
  subst y
  exact ⟨fun same ↦ ne (Option.some.inj (au.symm.trans same)),by'⟩

theorem one_exact : reached i t = roster i t ∪ look i t x := by
  refine Subset.antisymm ?_ (union_subset roster_sub look_sub)
  intro a ha
  cases mem_reached.mp ha with
  | start on => exact mem_union_left _ on
  | step prev edge =>
    have skip := (edge.ends run up vis).1
    cases prev with
    | step _ e => exact (skip (e.ends run up vis).2).elim
    | start on =>
      obtain ⟨j,rfl,⟨y,hit,eq⟩,_⟩ := edge
      have who : y = x := by
        by_contra diff
        exact sees_member_alert.mp (vis y diff) _ hit
      subst y
      exact mem_union_right _ (mem_look.mpr ⟨j,on,hit,eq⟩)

theorem one_card :
    (reached i t).card ≤ (members i t).card + ((roster i t).toRight.erase i).card := by
  rw [one_exact run up vis]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le look_card)

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
