module

public import Proofs.BeeKEM.Security.SelectLevelsExposureHistory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {α : Type} [DecidableEq α] {r b W : Nat} {S T : Finset α} {F : CoveringArray.Table α W}

def misses (S T : Finset α) (f : α → Bool) :=
  (S.filter fun a ↦ f a = false) ∪ (T.filter fun a ↦ f a = true)

theorem mem_misses {a : α} {f : α → Bool} :
    a ∈ misses S T f ↔ if f a then a ∈ T else a ∈ S := by
  cases e : f a <;> simp [misses,e]

theorem must_miss (S T : Finset α) (f : α → Bool) : S ∩ T ⊆ misses S T f := by
  intro a mem
  rw [mem_misses]
  split
  · exact (mem_inter.mp mem).2
  exact (mem_inter.mp mem).1

theorem miss_le {f : α → Bool} {L J : Finset α}
    (yes : ∀ a ∈ L, f a = true) (no : ∀ a ∈ J, f a = false) :
    (misses S T f).card ≤ (S ∩ T).card + ((S \ T) \ L).card + ((T \ S) \ J).card := by
  have sub : misses S T f ⊆ (S ∩ T) ∪ ((S \ T) \ L) ∪ ((T \ S) \ J) := by
    intro a mem
    rcases mem_union.mp mem with l|j
    · obtain ⟨s,off⟩ := mem_filter.mp l
      apply mem_union_left
      by_cases t : a ∈ T
      · exact mem_union_left _ (mem_inter.mpr ⟨s,t⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨s,t⟩,
        fun hit ↦ Bool.false_ne_true (off.symm.trans (yes a hit))⟩)
    obtain ⟨t,on⟩ := mem_filter.mp j
    by_cases s : a ∈ S
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨s,t⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨t,s⟩,
      fun hit ↦ Bool.false_ne_true ((no a hit).symm.trans on)⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))

def charge (b r : Nat) (S T : Finset α) :=
  (S ∩ T).card + ((S \ T).card - r) + ((T \ S).card - b*r)

theorem find_row (cover : Biased.Covers b r F) (S T : Finset α) :
    ∃ w, (misses S T (F w)).card ≤ charge b r S T := by
  obtain ⟨L,ls,nl⟩ := exists_subset_card_eq (min_le_left (S \ T).card r)
  obtain ⟨J,js,nj⟩ := exists_subset_card_eq (min_le_left (T \ S).card (b*r))
  have apart : Disjoint L J := disjoint_left.mpr fun _ l j ↦
    (mem_sdiff.mp (ls l)).2 (mem_sdiff.mp (js j)).1
  obtain ⟨w,yes,no⟩ := cover _ _ apart (nl.le.trans (min_le_right ..)) (nj.le.trans (min_le_right ..))
  refine ⟨w,(miss_le yes no).trans ?_⟩
  rw [card_sdiff_of_subset ls,card_sdiff_of_subset js,nl,nj,charge]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
