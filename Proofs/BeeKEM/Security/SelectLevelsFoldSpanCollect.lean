module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanDrop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

def others (i : Slot q) (t : Transcript (User m)) := (roster i t).erase (.inr i)

theorem child_others (edge : j ∈ children i t) : Sum.inr j ∈ others i t := by
  have ne : j ≠ i := fun eq ↦ (t.dag.ranked (before edge)).ne (by rw [eq])
  exact mem_erase.mpr ⟨fun eq ↦ ne (Sum.inr.inj eq),(child_iff.mp edge).1⟩

theorem children_bound : (children i t).card ≤ (others i t).card :=
  (card_le_card (show children i t ⊆ (others i t).toRight from
    fun _ hj ↦ mem_toRight.mpr (child_others hj))).trans card_toRight_le

noncomputable def collect (t : Transcript (User m)) : Nat → Slot q → Finset (Coord m q)
  | 0,i => others i t
  | d+1,i => others i t ∪ (children i t).biUnion (collect t d)

noncomputable def gathered (i : Slot q) (t : Transcript (User m)) :=
  collect t (omissions i t).card i

theorem others_sub (d : Nat) : others i t ⊆ collect t d i := by
  cases d with
  | zero => exact Subset.refl _
  | succ d => exact subset_union_left

theorem collect_mono (le : n ≤ d) : collect t n i ⊆ collect t d i := by
  induction n generalizing d i with
  | zero => exact others_sub _
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [collect,collect]
      refine union_subset_union (Subset.refl _) ?_
      intro a on
      obtain ⟨j,edge,ok⟩ := mem_biUnion.mp on
      exact mem_biUnion.mpr ⟨j,edge,ih (Nat.le_of_succ_le_succ le) ok⟩

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem self_roster : Sum.inr i ∈ roster i t := by
  by_contra no
  have on : Sum.inr i ∈ chosen (required hh i t) := mem_toRight.mp (LeafChoice.self_row hh i t)
  obtain ⟨j,_,x,alarm,eq⟩ := run.extra_link up (mem_sdiff.mpr ⟨on,no⟩)
  have lt := (Backtrack.info run up alarm).1
  rw [eq,Backtrack.number] at lt
  rcases mem_insert.mp alarm.1 with same|past
  · exact lt.ne same.symm
  exact lt.asymm (t.dag.ranked past)

theorem others_bound : (others i t).card + 1 ≤ (members i t).card :=
  (card_erase_add_one (self_roster run up)).trans_le card_image_le

theorem child_update (edge : j ∈ children i t) : IsUpdate t.log (j.val+1) :=
  run.row_update up (child_iff.mp edge).1

theorem one_level (on : a ∈ (chosen (required hh i t)).erase (.inr i)) :
    a ∈ others i t ∨ ∃ j ∈ children i t, a ∈ (chosen (required hh j t)).erase (.inr j) := by
  obtain ⟨ne,need⟩ := mem_erase.mp on
  by_cases now : a ∈ roster i t
  · exact .inl (mem_erase.mpr ⟨ne,now⟩)
  obtain ⟨j,row,alert,_,there⟩ := run.extra_current up (mem_sdiff.mpr ⟨need,now⟩)
  exact .inr ⟨j,child_iff.mpr ⟨row,alert⟩,mem_erase.mpr ⟨fun eq ↦ now (eq ▸ row),there⟩⟩

theorem cover_collect (enough : (omissions i t).card ≤ d) :
    (chosen (required hh i t)).erase (.inr i) ⊆ collect t d i := by
  induction d generalizing i with
  | zero =>
    intro a ha
    rcases one_level run up ha with now|⟨j,edge,_⟩
    · exact now
    exact (Nat.not_lt_zero _ ((drops edge).trans_le enough)).elim
  | succ d ih =>
    intro a ha
    rcases one_level run up ha with now|⟨j,edge,there⟩
    · exact mem_union_left _ now
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,edge,ih (child_update run up edge)
      (Nat.le_of_lt_succ ((drops edge).trans_le enough)) there⟩)

theorem cover : (chosen (required hh i t)).erase (.inr i) ⊆ gathered i t :=
  cover_collect run up le_rfl

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
