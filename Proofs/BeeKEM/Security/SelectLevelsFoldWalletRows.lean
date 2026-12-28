module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWalletMin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset TracePlan

variable {P : Suite} {n m q h : Nat} {hh : 0 < h} {k d j l : Nat}
    {t : Transcript (User m)} {i : Slot q} {s : View} {b : User m}

open Proximity

variable {v : BeeKEM.Sample (User m) P} {a : User m}

open Neighborhood (Coord)
open Online

open LeafChoice (blocked)
open Exposure (fee)

def earlierRows (i : Slot q) (t : Transcript (User m)) :=
  (Exposure.history q t).toRight.filter (· < i)

theorem mem_earlierRows {r : Slot q} :
    r ∈ earlierRows i t ↔ r < i ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧ r.val+1 ∈ s ∧ Query.update x (r.val+1) ∈ t.log := by
  rw [earlierRows,mem_filter,Exposure.history_right,and_comm]

theorem held_in_rows : Cuts.held k i t ⊆ earlierRows i t := by
  intro r mem
  obtain ⟨touch,seen⟩ := mem_inter.mp (mem_toRight.mp mem)
  exact mem_filter.mpr ⟨mem_toRight.mpr (Exposure.revealed_sub q k t seen),
    Replay.Nearby.before touch⟩

def walletBound (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min ((Exposure.reports t).card * k) ((LeafChoice.exposed t).card + (earlierRows i t).card)

theorem walletBound_le : walletBound k i t ≤ Exposure.limit q k t := by
  apply min_le_min le_rfl
  rw [← card_toLeft_add_card_toRight (u := Exposure.history q t),Exposure.history_left]
  exact Nat.add_le_add_left (card_le_card (filter_subset _ _)) _

theorem fee_count : (blocked k t).card + (Cuts.held k i t).card = (fee k i t).card := by
  rw [← card_toLeft_add_card_toRight (u := fee k i t),Exposure.fee_left]
  rfl

theorem wallet_count (run : Replay.RealLog q hh k t) :
    (fee k i t).card ≤ walletBound k i t := by
  apply le_min ((Exposure.fee_le run).trans (min_le_left _ _))
  rw [← fee_count]
  exact Nat.add_le_add (card_le_card (LeafChoice.blocked_subset k t)) (card_le_card held_in_rows)

theorem edits_fee : Cuts.edits hh k i t ≤ (fee k i t).card := by
  rw [← fee_count]
  exact Nat.add_le_add (min_le_right ..) (min_le_right ..)

theorem edits_need : Cuts.edits hh k i t ≤
    (Cuts.initial hh i t).card + (Cuts.old hh i t).card :=
  Nat.add_le_add (min_le_left ..) (min_le_left ..)

def localBound (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  min (walletBound k i t) (min (t.dag.past (i.val+1)).card (capacity (adds i t)))

variable (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem edits_local : Cuts.edits hh k i t ≤ localBound k i t :=
  le_min (edits_fee.trans (wallet_count run))
    (le_min (edits_need.trans (within_past run hit.2.2))
      (edits_need.trans (coords_of_adds run hit.2.2 le_rfl)))

theorem local_price {R : Nat} (full : Cuts.Full hh k i t)
    (bound : localBound k i t ≤ R) : Cuts.price hh k i t ≤ peak (q-1) R :=
  edits_peak ((Cuts.total_le run hit full).trans (Density.touched_bound run hit))
    ((edits_local run hit).trans bound)

theorem local_zero (none : localBound k i t = 0) :
    Cuts.Full hh k i t ∧ Cuts.price hh k i t = 1 := by
  have zero := Nat.eq_zero_of_le_zero ((edits_local run hit).trans none.le)
  exact ⟨zero_clear run hit zero,edits_zero.mp zero⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
