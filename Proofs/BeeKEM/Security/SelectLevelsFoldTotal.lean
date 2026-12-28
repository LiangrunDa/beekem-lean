module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAmount
public import Proofs.BeeKEM.Security.SelectLevelsDensityExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

open Cover (touched)
open Replay.Nearby (mem_active)

def total (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ((initial hh i t).card + (blocked k t).card) + ((old hh i t).card + (held k i t).card)

def edits (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min (initial hh i t).card (blocked k t).card + min (old hh i t).card (held k i t).card

theorem first_union (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    initial hh i t ∪ blocked k t ⊆ (touched i t.log).toLeft := by
  intro b mem
  rcases mem_union.mp mem with on|off
  · exact mem_toLeft.mpr (run.active_touched hit.2.2
      (mem_active.mpr ⟨by simp,mem_chosen.mp (mem_toLeft.mp on)⟩))
  obtain ⟨_,leak⟩ := LeafChoice.mem_exposed.mp (LeafChoice.blocked_subset k t off)
  exact mem_toLeft.mpr (Cover.of_leak leak)

theorem row_union (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    old hh i t ∪ held k i t ⊆ (touched i t.log).toRight := by
  intro j mem
  rcases mem_union.mp mem with on|off
  · obtain ⟨ne,yes⟩ := mem_erase.mp on
    exact mem_toRight.mpr (run.active_touched hit.2.2
      (mem_active.mpr ⟨fun eq ↦ ne (Sum.inr.inj eq),mem_chosen.mp (mem_toRight.mp yes)⟩))
  exact mem_toRight.mpr (mem_inter.mp (mem_toRight.mp off)).1

theorem total_le (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Full hh k i t) : total hh k i t ≤ (touched i t.log).card := by
  rw [total,← card_union_of_disjoint ok.initial_clear,← card_union_of_disjoint ok.row_clear,
    ← card_toLeft_add_card_toRight (u := touched i t.log)]
  exact Nat.add_le_add (card_le_card (first_union run hit)) (card_le_card (row_union run hit))

theorem price_total : price hh k i t ≤ 2^total hh k i t := by
  rw [total,pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)

theorem price_bound (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Full hh k i t) : price hh k i t ≤ 2^(q-1) :=
  price_total.trans (Nat.pow_le_pow_right (by decide)
    ((total_le run hit ok).trans (Density.touched_bound run hit)))

theorem price_edits (ok : Full hh k i t) :
    price hh k i t ≤ (max (m+1) (q+1))^edits hh k i t := by
  rw [edits,pow_add]
  exact Nat.mul_le_mul
    ((SplitRows.separate_pow ok.initial_clear).trans (Nat.pow_le_pow_left (le_max_left _ _) _))
    ((SplitRows.separate_pow ok.row_clear).trans (Nat.pow_le_pow_left (le_max_right _ _) _))

theorem edits_bound (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : Full hh k i t) : price hh k i t ≤ (q+1)^edits hh k i t := by
  have many := (total_le run hit ok).trans (Density.touched_bound run hit)
  unfold total at many
  have sep {a b : Nat} (small : a+b ≤ q+1) :
      (a+b).choose a ≤ (q+1)^min a b := by
    rcases le_total a b with le|le
    · rw [min_eq_left le]
      exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left small _)
    rw [min_eq_right le,Nat.choose_symm_add]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left small _)
  rw [edits,pow_add,price,firstCost,rowCost,Separator.fee,Separator.fee]
  exact Nat.mul_le_mul (sep (by omega)) (sep (by omega))

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
