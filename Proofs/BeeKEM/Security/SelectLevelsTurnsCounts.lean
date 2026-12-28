module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Timing (counter Checkpoint EntryLog Witness InOrder)
open TracePlan (required CheckedOld)
open Lineage (AllPCS)

variable {i j l : Slot q} {hh : 0 < h} {k r u : Nat} {t : Transcript (User m)}
    {b : User m} {s : View}

def counts (t : Transcript (User m)) (b : User m) :=
  (views t b).image fun s ↦ counter t.log s b

theorem mem_counts :
    u ∈ counts t b ↔ ∃ s, Query.compromise b s ∈ t.log ∧ counter t.log s b = u := by
  simp only [counts,mem_image,mem_views]

theorem bans_ordered (log : EntryLog t.dag t.log) (order : ordered t) :
    r ∈ bans k t b ↔ ∃ u ∈ counts t b, r ≤ u ∧ u < r+k := by
  rw [mem_bans]
  constructor
  · rintro ⟨s,leak,mem⟩
    exact ⟨_,mem_counts.mpr ⟨_,leak,rfl⟩,(ordered_segment log leak (order _ _ leak)).mp mem⟩
  rintro ⟨u,live,hit⟩
  obtain ⟨s,leak,rfl⟩ := mem_counts.mp live
  exact ⟨s,leak,(ordered_segment log leak (order _ _ leak)).mpr hit⟩

theorem ordered_one (log : EntryLog t.dag t.log) (order : ordered t) (b : User m) :
    bans 1 t b = counts t b := by
  ext r
  rw [bans_ordered log order]
  constructor
  · rintro ⟨u,mem,lo,hi⟩
    rwa [show r = u by omega]
  exact fun mem ↦ ⟨r,mem,le_rfl,Nat.lt_succ_self r⟩

theorem gaps (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t) (order : ordered t) :
    CheckedOld hh k i t ↔
      ∀ b, ∀ u ∈ counts t b, ∀ r ∈ want hh i t b, Timing.Gap k r u := by
  rw [checked_disjoint log hit]
  constructor
  · intro yes b u mem r need
    refine or_iff_not_imp_left.mpr fun le ↦ le_of_not_gt fun lt ↦ ?_
    exact disjoint_left.mp (yes b) need ((bans_ordered log order).mpr ⟨u,mem,not_lt.mp le,lt⟩)
  intro yes b
  apply disjoint_left.mpr
  intro r need bad
  obtain ⟨u,mem,le,lt⟩ := (bans_ordered log order).mp bad
  exact (yes b u mem r need).elim (not_lt.mpr le) lt.not_ge

def priorRanks (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (b : User m) (u : Nat) :=
  (want hh i t b).filter (· ≤ u)

theorem predecessor (log : EntryLog t.dag t.log) (hit : Screen.Accept k i.val t)
    (order : ordered t) :
    CheckedOld hh k i t ↔ ∀ b, ∀ u ∈ counts t b, (priorRanks hh i t b u).Nonempty →
      (priorRanks hh i t b u).sup id + k ≤ u := by
  rw [gaps log hit order]
  constructor
  · intro ok b u mem live
    have old : (priorRanks hh i t b u).sup id ∈ priorRanks hh i t b u := by
      simpa using sup_mem_of_nonempty (f := id) live
    obtain ⟨need,le⟩ := mem_filter.mp old
    exact (ok b u mem _ need).resolve_left (not_lt.mpr le)
  intro yes b u mem r need
  rcases lt_or_ge u r with lt|le
  · exact .inl lt
  have old : r ∈ priorRanks hh i t b u := mem_filter.mpr ⟨need,le⟩
  exact .inr ((Nat.add_le_add_right (show r ≤ (priorRanks hh i t b u).sup id from
    le_sup (f := id) old) k).trans (yes b u mem ⟨_,old⟩))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Turns
