module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartLink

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

open Relation

noncomputable def visits (i : Slot q) (t : Transcript (User m)) : Finset (Slot q) := by
  classical
  exact univ.filter (ReflTransGen (Link t) i)

noncomputable def scope (i : Slot q) (t : Transcript (User m)) :=
  (visits i t).biUnion fun j ↦ others j t

theorem visit_iff : j ∈ visits i t ↔ ReflTransGen (Link t) i j := by
  classical
  simp only [visits,mem_filter,mem_univ,true_and]

theorem scope_iff : a ∈ scope i t ↔ ∃ j, ReflTransGen (Link t) i j ∧ a ∈ others j t := by
  simp only [scope,mem_biUnion,visit_iff]

theorem others_scope : others i t ⊆ scope i t :=
  fun _ on ↦ scope_iff.mpr ⟨i,.refl,on⟩

theorem Link.scope_sub (edge : Link t i j) : scope j t ⊆ scope i t := by
  intro a ha
  obtain ⟨l,path,mem⟩ := scope_iff.mp ha
  exact scope_iff.mpr ⟨l,path.head edge,mem⟩

theorem scope_collect (enough : depth i t ≤ d) : scope i t ⊆ collect t d i := by
  intro a ha
  obtain ⟨j,path,on⟩ := scope_iff.mp ha
  clear ha
  induction path using ReflTransGen.head_induction_on generalizing d with
  | refl => exact others_sub _ on
  | @head i l edge _ ih =>
    have lt := edge.drop.trans_le enough
    cases d with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ d =>
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,edge.1,ih (Nat.le_of_lt_succ lt)⟩)

theorem scope_gathered : scope i t ⊆ gathered i t := scope_collect depth_le

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem scope_cover :
    (chosen (required hh i t)).erase (.inr i) ⊆ scope i t := by
  have claim (d : Nat) (enough : depth i t ≤ d) :
      (chosen (required hh i t)).erase (.inr i) ⊆ scope i t := by
    induction d generalizing i with
    | zero =>
      intro a ha
      rcases step_link run up ha with now|⟨j,edge,_⟩
      · exact others_scope now
      exact (Nat.not_lt_zero _ (edge.drop.trans_le enough)).elim
    | succ d ih =>
      intro a ha
      rcases step_link run up ha with now|⟨j,edge,there⟩
      · exact others_scope now
      exact edge.scope_sub (ih (child_update run up edge.1)
        (Nat.le_of_lt_succ (edge.drop.trans_le enough)) there)
  exact claim _ le_rfl

theorem visit_update (hj : j ∈ visits i t) :
    j.val+1 ∈ t.dag.atEvent (i.val+1) ∧ IsUpdate t.log (j.val+1) := by
  have path := visit_iff.mp hj
  clear hj
  induction path with
  | refl => exact ⟨mem_insert_self ..,up⟩
  | tail _ edge ih =>
    exact ⟨t.dag.event_closed _ _ ih.1 (before edge.1),child_update run ih.2 edge.1⟩

theorem scope_rows (size : ∀ j ∈ visits i t, (members j t).card ≤ w+1) :
    (scope i t).card ≤ (visits i t).card * w := by
  apply card_biUnion_le_card_mul
  intro j hj
  exact Nat.le_of_succ_le_succ ((others_bound run (visit_update run up hj).2).trans (size j hj))

theorem scope_width (width : Width i t w r) (enough : depth i t ≤ d) :
    (scope i t).card ≤ allowance w r d :=
  (card_le_card (scope_collect enough)).trans (collect_bound run up width d)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
