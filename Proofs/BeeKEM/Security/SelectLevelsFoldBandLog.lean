module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandGrades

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

def atCut (i : Slot q) (t : Transcript (User m)) (s : View) :=
  univ.filter fun b ↦ (Roster.replay t.dag t.log (i.val+1) s b).isSome = true

noncomputable def cohort (i : Slot q) (t : Transcript (User m)) (s : View) : Finset (User m) := by
  classical
  exact (atCut i t (t.dag.prior s)) ∪
    univ.filter fun x ↦ ∃ a ∈ t.dag.batch s, joins t a = some x

theorem cohort_iff : x ∈ cohort i t s ↔
    x ∈ atCut i t (t.dag.prior s) ∨ ∃ a ∈ t.dag.batch s, joins t a = some x := by
  classical
  simp only [cohort,mem_union,mem_filter,mem_univ,true_and]

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
include log mem

theorem atCut_iff (sub : s ⊆ v.seen) : x ∈ atCut i t s ↔ (v.net.materialize s).Member x := by
  rw [atCut,mem_filter,and_iff_right (mem_univ _),Option.isSome_iff_ne_none,
    ne_eq,(log.replay_tied mem sub).none_iff]
  exact Option.ne_none_iff_exists'

theorem cohort_contains (sub : s ⊆ v.seen) :
    Proximity.Bands.Contains v.net s (cohort i t s) := by
  constructor
  · intro b live
    apply cohort_iff.mpr
    left
    rw [← log.graph]
    exact (atCut_iff log mem ((filter_subset ..).trans sub)).mpr live
  intro a ha b add
  exact cohort_iff.mpr (.inr ⟨a,by rwa [← log.graph],
    (joins_iff log (sub (v.net.dag.batch_sub _ ha))).mp add⟩)

theorem cohort_people (sub : s ⊆ t.dag.atEvent (i.val+1)) :
    cohort i t s ⊆ people i t := by
  have all := v.net.dag.event_subset v.closed mem
  have pool := people_within log mem
  rw [← log.graph] at sub
  intro b hb
  rw [cohort_iff,← log.graph] at hb
  rcases hb with old|⟨a,ha,join⟩
  · have le : v.net.dag.prior s ⊆ v.net.dag.atEvent (i.val+1) := (filter_subset ..).trans sub
    exact (pool.subset le).member v.honest (le.trans all)
      ((atCut_iff log mem (le.trans all)).mp old)
  have here := sub (v.net.dag.batch_sub s ha)
  exact pool.join _ here _ ((joins_iff log (all here)).mpr join)

theorem members_cohort (bar : Barrier t.dag s (t.dag.atEvent (i.val+1)))
    (hj : j.val+1 ∈ t.dag.batch s) : members j t ⊆ cohort i t s := by
  rw [← log.graph] at bar hj
  have all := v.net.dag.event_subset v.closed mem
  have sub := bar.sub.trans all
  have cl := Bands.closed bar (v.net.dag.event_closed _)
  intro b hb
  exact (cohort_contains log mem sub).event v.honest sub cl hj
    ((member_iff log (sub (v.net.dag.batch_sub _ hj))).mp hb)

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
