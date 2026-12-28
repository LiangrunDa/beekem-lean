module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartTally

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

def Link (t : Transcript (User m)) (i j : Slot q) : Prop :=
  j ∈ children i t ∧ tally j t < tally i t

noncomputable def depth (i : Slot q) (t : Transcript (User m)) :=
  min (omissions i t).card (tally i t)

theorem Link.drop (edge : Link t i j) : depth j t < depth i t := by
  have lt := drops edge.1
  have small := edge.2
  unfold depth
  omega

theorem depth_le : depth i t ≤ (omissions i t).card := min_le_left _ _

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem tally_le : tally i t ≤ (departures i t).card * (people i t).card := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,_⟩ := Lineage.update hh K e f k x y w B i up
    exact tally_bound (Roster.aligned_derived D k (x,y) w B f) mem

theorem depth_bound : depth i t ≤ (departures i t).card * (people i t).card :=
  (min_le_right _ _).trans (tally_le run up)

theorem step_link (on : a ∈ (chosen (required hh i t)).erase (.inr i)) :
    a ∈ others i t ∨ ∃ j, Link t i j ∧ a ∈ (chosen (required hh j t)).erase (.inr j) := by
  obtain ⟨ne,need⟩ := mem_erase.mp on
  by_cases now : a ∈ roster i t
  · exact .inl (mem_erase.mpr ⟨ne,now⟩)
  have upd (j : Slot q) (edge : j ∈ children i t) := child_update run up edge
  right
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    have alloc := allocated_derived hh K e f k x y w B limit room
    have log := Roster.aligned_derived D k (x,y) w B f
    have auth := ProximityLog.derived D k (x,y) w B f
    rw [required_eq hh K e f k i x y w B limit room inj up] at need
    obtain ⟨j,edge,seen,_,lt,there⟩ := depart_step (S := univ) log mem alloc inj
      sent auth ⟨mem_univ _,fun _ _ _ _ ↦ mem_univ _⟩ need now
    refine ⟨j,⟨edge,?_⟩,?_⟩
    · exact (tally_eq log seen).trans_lt (lt.trans_eq (tally_eq log mem).symm)
    rw [required_eq hh K e f k j x y w B limit room inj (upd j edge)]
    exact there

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
