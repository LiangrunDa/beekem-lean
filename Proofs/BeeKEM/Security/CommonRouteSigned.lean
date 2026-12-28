module

public import Proofs.BeeKEM.Security.LiveAllowedTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory Batch.Path Finset AllowedTargets

variable {P : Suite} {W : Type} {n h N B L : Nat}

theorem telescope (p : Nat → Bool → ℝ) (d : Fin L → Bool → ℝ)
    (step : ∀ j b, p j.val b - p (j.val+1) b = d j b) :
    diff (p 0) - diff (p L) = ∑ j, diff (d j) := by
  rw [← sum_range_sub' (fun k ↦ diff (p k)) L, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [diff, diff, sub_sub_sub_comm, step, step, diff]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

section Single

variable (S : Sources P W) (p : Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include root

theorem raw_prefix (D : Raw.Cells P W n h N L)
    (align : ∀ j b, (D j b).Aligned)
    (step : ∀ j b, p j.val b - p (j.val+1) b = (D j b).prob S 0 - (D j b).prob S h) :
    diff (p 0) - diff (p L) =
      2 * (L : ℝ) * h * (diff (Raw.testH D S) + diff (Raw.testE D S) + diff (Raw.testOut D S)) := by
  rw [telescope p _ step, mul_add, mul_add, Raw.testH, Raw.nike, Raw.testE, Raw.se,
    Raw.testOut, Raw.output, Raw.compile_signed, Raw.compile_signed, Raw.compile_signed,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [diff]
  linear_combination (D j true).signed S root (align j true) -
    (D j false).signed S root (align j false)

theorem flex_prefix (D : Flex.Cells P W n h N L)
    (step : ∀ j b, p j.val b - p (j.val+1) b = (D j b).prob S 0 - (D j b).prob S h) :
    diff (p 0) - diff (p L) =
      2 * (L : ℝ) * h * (diff (Flex.testH D S) + diff (Flex.testE D S)) := by
  rw [telescope p _ step, mul_add, Flex.testH, Flex.nike, Flex.testE, Flex.se,
    Flex.compile_signed, Flex.compile_signed, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [diff]
  linear_combination (D j true).signed S root - (D j false).signed S root

end Single

theorem raw_single (D : Raw.Cells P W n h N L) (S : Sources P W) (p : Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : ∀ j b, (D j b).Aligned)
    (step : ∀ j b, p j.val b - p (j.val+1) b = (D j b).prob S 0 - (D j b).prob S h)
    (last : diff (p L) = 0) :
    diff (p 0) = 2 * (L : ℝ) * h *
      (diff (Raw.testH D S) + diff (Raw.testE D S) + diff (Raw.testOut D S)) := by
  rw [← raw_prefix S p root D align step, last, sub_zero]

theorem flex_single (D : Flex.Cells P W n h N L) (S : Sources P W) (p : Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (step : ∀ j b, p j.val b - p (j.val+1) b = (D j b).prob S 0 - (D j b).prob S h)
    (last : diff (p L) = 0) :
    diff (p 0) = 2 * (L : ℝ) * h * (diff (Flex.testH D S) + diff (Flex.testE D S)) := by
  rw [← flex_prefix S p root D step, last, sub_zero]

theorem raw_signed (D : Fin B → Raw.Cells P W n h N L) (S : Sources P W)
    (p : Fin B → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : ∀ i j b, (D i j b).Aligned)
    (step : ∀ i j b, p i j.val b - p i (j.val+1) b =
      (D i j b).prob S 0 - (D i j b).prob S h)
    (last : ∀ i, diff (p i L) = 0) :
    (∑ i, diff (p i 0)) = 2 * (B : ℝ) * L * h *
      (diff (Raw.testH (combine D) S) + diff (Raw.testE (combine D) S) +
        diff (Raw.testOut (combine D) S)) := by
  rw [mul_add, mul_add, Raw.testH, Raw.testE, Raw.testOut, Raw.nike, Raw.se, Raw.output,
    AllowedTargets.rate, AllowedTargets.rate, AllowedTargets.rate,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← mul_add]
  exact raw_single (D i) S (p i) root (align i) (step i) (last i)

theorem flex_signed (D : Fin B → Flex.Cells P W n h N L) (S : Sources P W)
    (p : Fin B → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (step : ∀ i j b, p i j.val b - p i (j.val+1) b =
      (D i j b).prob S 0 - (D i j b).prob S h)
    (last : ∀ i, diff (p i L) = 0) :
    (∑ i, diff (p i 0)) = 2 * (B : ℝ) * L * h *
      (diff (Flex.testH (combine D) S) + diff (Flex.testE (combine D) S)) := by
  rw [mul_add, Flex.testH, Flex.testE, Flex.nike, Flex.se,
    derived_rate, derived_rate, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add]
  exact flex_single (D i) S (p i) root (step i) (last i)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
