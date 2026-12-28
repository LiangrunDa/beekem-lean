module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentDual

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

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}
variable {F : CoveringArray.Table (Coord m q) W} {l : Fin h}

theorem fixed_zero (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    fixed hh k i t 0 = (above hh i t 1).card := by
  rw [fixed,high_pos hh Nat.one_pos,low_zero,card_empty,add_zero]

theorem fixed_leaf (hh : 0 < h) :
    fixed hh k i t 0 ≤ LeafChoice.price hh k i t := by
  rw [fixed_zero,LeafChoice.price]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply le_min
  · apply card_le_card
    intro j mem
    obtain ⟨seen,gt⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨seen,lt_trans Nat.zero_lt_one gt⟩
  apply card_le_card
  intro j mem
  obtain ⟨seen,gt⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨seen,Or.inr gt⟩

variable (run : Replay.RealLog q hh k t)
    (top : (Evidence.byLog q h k t).optimal.keep i = h)
include run top

theorem fixed_flat (cap : d ≤ h) :
    fixed hh k i t (d-1) ≤ (LeafChoice.blocked k t).card + (Strata.rows hh k i t d).card := by
  rw [Strata.total_cost run top cap]
  cases d with
  | zero =>
    rw [Nat.zero_sub,fixed_zero]
    refine le_trans (card_le_card ?_) (Nat.le_add_left _ _)
    intro j mem
    obtain ⟨seen,gt⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨seen,lt_trans Nat.zero_lt_one gt⟩
  | succ d =>
    rw [Nat.succ_sub_one,fixed,high_pos hh (Nat.succ_pos _),add_comm,
      ← low_pos run (Nat.succ_pos _) cap]
    exact Nat.add_le_add_right (card_le_card (low_sub h k d)) _

theorem possible_iff : Possible hh k R i t ↔
    ¬ ∃ G, Match hh k i t G ∧ G.card = R+1 := by
  rw [← fixed_iff hh top]
  refine ⟨?_,Or.inr⟩
  rintro ((leaf|flat)|yes)
  · exact ⟨0,hh,(fixed_leaf hh).trans leaf⟩
  · obtain ⟨d,cap,small⟩ := (Strata.rows_iff hh top).mpr flat
    exact ⟨d-1,by omega,(fixed_flat run top cap).trans small⟩
  exact yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
