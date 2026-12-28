module

public import Proofs.BeeKEM.Security.SelectLevelsRecent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {r k R : Nat}
    {a : Coord m q} {hh : 0 < h}

def stale (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  active i (required hh i t) \ recent i t

theorem mem_stale : a ∈ stale hh i t ↔
    a ≠ .inr i ∧ value (required hh i t).leaves a = true ∧ a ∉ recent i t := by
  rw [stale,mem_sdiff,mem_active,and_assoc]

theorem recent_of_not_stale (issued : IsUpdate t.log (i.val+1))
    (on : value (required hh i t).leaves a = true) (out : a ∉ stale hh i t) : a ∈ recent i t := by
  by_cases eq : a = .inr i
  · exact eq ▸ target_recent issued
  exact by_contra fun no ↦ out (mem_stale.mpr ⟨eq,on,no⟩)

theorem stale_empty (issued : IsUpdate t.log (i.val+1)) :
    stale hh i t = ∅ ↔ ∀ a, value (required hh i t).leaves a = true → a ∈ recent i t := by
  refine ⟨fun eq _ on ↦ recent_of_not_stale issued on (by rw [eq]; simp),fun all ↦ ?_⟩
  apply eq_empty_of_forall_notMem
  intro a mem
  obtain ⟨_,on,no⟩ := mem_stale.mp mem
  exact no (all a on)

theorem active_count (hh : 0 < h) (issued : IsUpdate t.log (i.val+1)) :
    (active i (required hh i t)).card ≤ m + (stale hh i t).card := by
  let A := active i (required hh i t)
  have sub : insert (.inr i) A ⊆ recent i t ∪ stale hh i t := by
    intro a mem
    rcases mem_insert.mp mem with rfl|on
    · exact mem_union_left _ (target_recent issued)
    by_cases latest : a ∈ recent i t
    · exact mem_union_left _ latest
    exact mem_union_right _ (mem_sdiff.mpr ⟨on,latest⟩)
  have lt := (card_le_card sub).trans (card_union_le ..)
  have omitTarget : Sum.inr i ∉ A := fun mem ↦ (mem_active.mp mem).1 rfl
  rw [card_insert_of_notMem omitTarget] at lt
  have bound := recent_card i t
  change A.card ≤ _
  omega

theorem count_active (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    count hh i t ≤ (active i (required hh i t)).card := by
  rw [count,Replay.Nearby.edits_blank]
  exact card_le_card inter_subset_right

theorem count_le (hh : 0 < h) (issued : IsUpdate t.log (i.val+1)) :
    count hh i t ≤ m + (stale hh i t).card :=
  (count_active hh i t).trans (active_count hh issued)
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
