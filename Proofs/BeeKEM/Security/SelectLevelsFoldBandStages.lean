module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBandWarnings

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

noncomputable def stages (i : Slot q) (t : Transcript (User m)) : Finset Nat :=
  (univ.filter fun j : Slot q ↦ j.val+1 ∈ warnings i t ∧ tally j t < tally i t).image
    fun j ↦ tally j t

theorem stage_iff : c ∈ stages i t ↔
    ∃ j : Slot q, j.val+1 ∈ warnings i t ∧ tally j t < tally i t ∧ tally j t = c := by
  simp only [stages,mem_image,mem_filter,mem_univ,true_and,and_assoc]

theorem Link.stages_sub (edge : Link t i j) : stages j t ⊂ stages i t := by
  have included : stages j t ⊆ stages i t := by
    intro c hc
    obtain ⟨l,hl,lt,rfl⟩ := stage_iff.mp hc
    exact stage_iff.mpr ⟨l,warnings_mono (mem_insert_of_mem (before edge.1)) hl,
      lt.trans edge.2,rfl⟩
  refine ⟨included,fun back ↦ ?_⟩
  have yes := warning_iff.mpr (child_iff.mp edge.1).2
  have member := back (stage_iff.mpr ⟨j,yes,edge.2,rfl⟩)
  obtain ⟨_,_,lt,eq⟩ := stage_iff.mp member
  exact lt.ne eq

theorem stages_tally : (stages i t).card ≤ tally i t := by
  rw [← card_range (tally i t)]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨_,_,lt,rfl⟩ := stage_iff.mp hc
  exact mem_range.mpr lt

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
include log mem

local notation "view" => v.net.dag.atEvent (i.val+1)

theorem warnings_selected : Selected v.net (view) (warnings i t) := by
  intro e he flag
  have seen := v.net.dag.event_subset v.closed mem he
  obtain ⟨c,hc,pair⟩ := warning_witness flag
  rw [← remove_eq log mem] at hc
  rw [← log.graph] at pair
  exact ⟨(rotates_eq log seen).trans (warning_update flag),c,hc,pair⟩

theorem used_eq : Bands.used v.net (view) (warnings i t) = relevant i t := by
  ext c
  rw [used_iff,relevant_iff,← remove_eq log mem,← log.graph]

theorem local_bound (size : LocalSize i t w) : Bands.Local v.net (view) (warnings i t) w := by
  intro s bar j hj flag
  have sub := bar.sub.trans (v.net.dag.event_subset v.closed mem)
  rw [log.graph] at bar hj
  exact ⟨_,cohort_contains log mem sub,size s bar j hj flag⟩

theorem stages_grades : stages i t ⊆ grades v.net v.ops univ (view) (warnings i t) := by
  intro c hc
  obtain ⟨j,hj,_,rfl⟩ := stage_iff.mp hc
  have see := warning_mem hj
  rw [← log.graph] at see
  exact mem_grades.mpr ⟨_,see,hj,
    (tally_eq log (v.net.dag.event_subset v.closed mem see)).symm⟩

theorem stages_bound (size : LocalSize i t w) :
    (stages i t).card ≤ (relevant i t).card * (w+2) := by
  have upper := grades_bound (M := univ) v.honest (v.net.dag.event_subset v.closed mem)
    (v.net.dag.event_closed _) (warnings_selected log mem) (local_bound log mem size)
  rw [used_eq log mem] at upper
  exact (card_le_card (stages_grades log mem)).trans upper

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
