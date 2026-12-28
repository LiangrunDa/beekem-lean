module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandStages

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

open Proximity Proximity.Bands

variable {v : BeeKEM.Sample (User m) P} {s z : View} {e f a' : Nat}

open Relation

structure RowSize (i : Slot q) (t : Transcript (User m)) (w : Nat) : Prop where
  root : (members i t).card ≤ w+1
  next : ∀ j : Slot q, j.val+1 ∈ warnings i t → (members j t).card ≤ w+1

theorem RowSize.child (size : RowSize i t w) (edge : Link t i j) : RowSize j t w :=
  ⟨size.next j (warning_iff.mpr (child_iff.mp edge.1).2),
    fun l hl ↦ size.next l (warnings_mono (mem_insert_of_mem (before edge.1)) hl)⟩

noncomputable def links (i : Slot q) (t : Transcript (User m)) :=
  (children i t).filter fun j ↦ tally j t < tally i t

theorem links_iff : j ∈ links i t ↔ Link t i j := by
  rw [links,mem_filter]
  rfl

theorem split_scope : scope i t = others i t ∪ (links i t).biUnion (fun j ↦ scope j t) := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨l,path,on⟩ := scope_iff.mp ha
    rcases path.cases_head with rfl|⟨j,edge,tail⟩
    · exact mem_union_left _ on
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,links_iff.mpr edge,scope_iff.mpr ⟨l,tail,on⟩⟩)
  refine union_subset others_scope ?_
  intro a ha
  obtain ⟨j,hj,on⟩ := mem_biUnion.mp ha
  exact (links_iff.mp hj).scope_sub on

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem local_rows (small : (members i t).card ≤ w+1) (size : LocalSize i t w) :
    RowSize i t w := by
  refine ⟨small,?_⟩
  intro j flag
  obtain ⟨s,bar,last⟩ := Bands.locate t.dag (warning_mem flag)
  have bound := size s bar _ last flag
  refine le_trans ?_ bound
  apply card_le_card
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    exact members_cohort (Roster.aligned_derived D k (x,y) w B f) mem bar last

theorem stage_count (size : LocalSize i t w) :
    (stages i t).card ≤ (relevant i t).card * (w+2) := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    exact stages_bound (Roster.aligned_derived D k (x,y) w B f) mem size

theorem scope_stages (size : RowSize i t w) (enough : (stages i t).card ≤ d) :
    (scope i t).card ≤ allowance w w d := by
  induction d generalizing i with
  | zero =>
    have off : links i t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j edge
      exact (Nat.not_lt_zero _ ((card_lt_card (links_iff.mp edge).stages_sub).trans_le enough))
    rw [split_scope,off]
    simpa [allowance] using
      Nat.le_of_succ_le_succ ((others_bound run up).trans size.root)
  | succ d ih =>
    have root := Nat.le_of_succ_le_succ ((others_bound run up).trans size.root)
    have num : (links i t).card ≤ w :=
      (card_le_card (show links i t ⊆ children i t from filter_subset ..)).trans
        (children_bound.trans root)
    rw [split_scope,allowance]
    refine (card_union_le ..).trans (Nat.add_le_add root ?_)
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ num)
    intro j hj
    have edge := links_iff.mp hj
    have update := child_update run up edge.1
    have len := size.child edge
    exact ih update len (Nat.le_of_lt_succ ((card_lt_card edge.stages_sub).trans_le enough))

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
