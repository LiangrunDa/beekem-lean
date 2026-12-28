module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentPrice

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

theorem high_zero (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) :
    (high hh i t 0).card = TracePlan.count hh i t := by
  unfold TracePlan.count
  congr 1
  ext c
  rw [high,mem_filter,Retention.mem_edits]
  apply and_congr_right
  intro _
  cases c <;> simp [base,want,Replay.Nearby.blank,Nat.pos_iff_ne_zero]

theorem low_zero (h k : Nat) (i : Slot q) (t : Transcript (User m)) :
    low h k i t 0 = ∅ := by
  ext c
  cases c <;> simp [low,base]

theorem high_pos (hh : 0 < h) (pos : 0 < d) :
    (high hh i t d).card = (above hh i t d).card := by
  have eq : (high hh i t d).toLeft = ∅ := by
    ext b
    have le := LeafChoice.bit_bound ((required hh i t).initial b)
    simp [high,base,pos,level,le.not_gt]
  have right : (high hh i t d).toRight = above hh i t d := by
    ext j
    rw [mem_toRight,high,mem_filter,Strata.above,Lineage.higher,mem_filter,mem_toRight]
    rfl
  rw [← card_toLeft_add_card_toRight,eq,card_empty,zero_add,right]

theorem low_pos (run : Replay.RealLog q hh k t) (pos : 0 < d) (le : d ≤ h) :
    (low h k i t d).card = debt h k i t d := by
  have eq : (low h k i t d).toLeft = LeafChoice.blocked k t := by
    rw [← LeafChoice.initial_true (i := i) (h := h) (required hh i t)]
    ext x
    simp only [low,mem_toLeft,mem_filter,base,level,decide_eq_true pos,Bool.toNat_true,
      Evidence.initial_eq,LeafChoice.initialCosts]
    cases (Evidence.byLog q h k t).initial x <;> simp
  have right : (low h k i t d).toRight = below h k i t d := by
    ext j
    rw [mem_toRight,low,mem_filter,Strata.mem_below run le,mem_toRight]
    rfl
  rw [← card_toLeft_add_card_toRight,eq,right,debt]

theorem charge_zero (run : Replay.RealLog q hh k t) (i : Slot q) (b r : Nat) :
    price hh k b r i t 0 =
      (above hh i t 1).card + offset b r
        (TracePlan.count hh i t - (above hh i t 1).card) (fee k i t).card := by
  rw [price,fixed,rise,fall,high_zero,high_pos hh Nat.one_pos,low_zero,card_empty,add_zero,
    low_pos run Nat.one_pos hh,Nat.sub_zero,Exposure.fee_eq run]

theorem charge_pos (run : Replay.RealLog q hh k t) (i : Slot q) (b r : Nat)
    (pos : 0 < d) (lt : d < h) :
    price hh k b r i t d = (above hh i t (d+1)).card + debt h k i t d +
      offset b r ((above hh i t d).card - (above hh i t (d+1)).card)
        (debt h k i t (d+1) - debt h k i t d) := by
  rw [price,fixed,rise,fall,high_pos hh (Nat.succ_pos _),high_pos hh pos,
    low_pos run pos lt.le,low_pos run (Nat.succ_pos _) lt]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
