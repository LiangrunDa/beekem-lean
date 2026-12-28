module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCollect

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

def Width (i : Slot q) (t : Transcript (User m)) (w r : Nat) : Prop :=
  ∀ j : Slot q, j.val+1 ∈ t.dag.atEvent (i.val+1) → IsUpdate t.log (j.val+1) →
    (members j t).card ≤ w+1 ∧ (children j t).card ≤ r

theorem Width.child (small : Width i t w r) (edge : j ∈ children i t) :
    Width j t w r :=
  fun l hl ↦ small l (t.dag.event_subset (t.dag.event_closed _)
    (mem_insert_of_mem (before edge)) hl)

def allowance (w r : Nat) : Nat → Nat
  | 0 => w
  | d+1 => w + r * allowance w r d

theorem allowance_one (w d : Nat) : allowance w 1 d = w * (d+1) := by
  induction d with
  | zero => simp [allowance]
  | succ d ih => rw [allowance,one_mul,ih,Nat.mul_succ w (d+1),Nat.add_comm]

variable (run : Replay.RealLog q hh k t)
include run

theorem width_of_rosters (size : ∀ j : Slot q, j.val+1 ∈ t.dag.atEvent (i.val+1) →
    IsUpdate t.log (j.val+1) → (members j t).card ≤ w+1) :
    Width i t w w := by
  intro j hj up
  have len := size j hj up
  exact ⟨len,children_bound.trans (Nat.le_of_succ_le_succ ((others_bound run up).trans len))⟩

theorem width_of_pool (small : m ≤ w) (i : Slot q) : Width i t w w :=
  width_of_rosters run (fun _ _ _ ↦ (members_le ..).trans (Nat.succ_le_succ small))

variable (up : IsUpdate t.log (i.val+1))
include up

theorem people_mono (seen : j.val+1 ∈ t.dag.atEvent (i.val+1)) :
    people j t ⊆ people i t := by
  have mono := t.dag.event_subset (t.dag.event_closed _) seen
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    let v := D.derivedFinal f B k w (x,y)
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    have log := Roster.aligned_derived D k (x,y) w B f
    have sub := v.net.dag.event_subset v.closed mem
    rw [log.graph] at sub
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases (mem_filter.mp ha).2 with cr|add
    · exact .inl ((log.creator mem).trans ((log.creator (sub seen)).symm.trans cr))
    exact .inr (image_mono _ mono add)

theorem width_of_people (small : (people i t).card ≤ w+1) : Width i t w w := by
  refine width_of_rosters run fun j hj update ↦ ?_
  exact (card_le_card ((run.members_people update).trans (people_mono run up hj))).trans small

theorem collect_bound (width : Width i t w r) (d : Nat) :
    (collect t d i).card ≤ allowance w r d := by
  induction d generalizing i with
  | zero =>
    exact Nat.le_of_succ_le_succ ((others_bound run up).trans
      (width i (mem_insert_self ..) up).1)
  | succ d ih =>
    obtain ⟨len,few⟩ := width i (mem_insert_self ..) up
    rw [collect,allowance]
    refine (card_union_le ..).trans (Nat.add_le_add
      (Nat.le_of_succ_le_succ ((others_bound run up).trans len)) ?_)
    exact (card_biUnion_le_card_mul _ _ _ fun j edge ↦
      ih (child_update run up edge) (width.child edge)).trans (Nat.mul_le_mul_right _ few)

theorem gathered_bound (width : Width i t w r) (depth : (omissions i t).card ≤ d) :
    (gathered i t).card ≤ allowance w r d :=
  (card_le_card (collect_mono depth)).trans (collect_bound run up width d)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
