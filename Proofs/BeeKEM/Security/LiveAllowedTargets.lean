module

public import Proofs.BeeKEM.Security.PlainFinite
public import Proofs.BeeKEM.Security.LaterFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.AllowedTargets

open MeasureTheory Batch.Path Finset

variable {P : Suite} {W T : Type} {n h N B L : Nat}

section Product

variable {α : Type} (D : Fin B → Fin L → α)

def combine : Fin (B*L) → α :=
  fun j ↦ D (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem combine_apply (i : Fin B) (j : Fin L) :
    combine D (finProdFinEquiv (i,j)) = D i j := by
  simp [combine]

end Product

section Raw

variable (D : Fin B → Raw.Cells P W n h N L)

theorem rate (f : Raw.Delivery P W n h N → Fin h → T) (H : T → Bool → ℝ) :
    2 * (B : ℝ) * L * h * diff ((Raw.compile (combine D) f).prob H) =
      ∑ i, 2 * (L : ℝ) * h * diff ((Raw.compile (D i) f).prob H) := by
  have scale : 2 * (B : ℝ) * L * h = 2 * ((B*L : Nat) : ℝ) * h := by
    rw [Nat.cast_mul, mul_assoc 2]
  rw [scale, Raw.compile_signed, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [combine_apply, Raw.compile_signed]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P W)
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (p : Fin B → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : ∀ i j b, (D i j b).Aligned)
    (step : ∀ i j b, p i j.val b = (D i j b).prob S 0 ∧
      p i (j.val+1) b = (D i j b).prob S h)
    (last : ∀ i, diff (p i L) = 0)

include root align step last

theorem signed :
    (∑ i, diff (p i 0)) = 2 * (B : ℝ) * L * h *
      (diff (Raw.testH (combine D) S) + diff (Raw.testE (combine D) S) +
        diff (Raw.testOut (combine D) S)) := by
  rw [mul_add, mul_add, Raw.testH, Raw.testE, Raw.testOut, Raw.nike, Raw.se, Raw.output,
    rate, rate, rate, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← mul_add]
  exact Raw.signed (D i) S (p i) root (align i) (step i) (last i)

theorem bound :
    |∑ i, diff (p i 0)| ≤ 2 * (B : ℝ) * L * h *
      (|diff (Raw.testH (combine D) S)| + |diff (Raw.testE (combine D) S)| +
        |diff (Raw.testOut (combine D) S)|) := by
  rw [signed D S p root align step last, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (B : ℝ) * L * h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Raw

section Derived

variable (D : Fin B → Flex.Cells P W n h N L)

theorem derived_rate (f : Flex.Delivery P W n h N → Fin h → T) (H : T → Bool → ℝ) :
    2 * (B : ℝ) * L * h * diff ((Flex.compile (combine D) f).prob H) =
      ∑ i, 2 * (L : ℝ) * h * diff ((Flex.compile (D i) f).prob H) := by
  have scale : 2 * (B : ℝ) * L * h = 2 * ((B*L : Nat) : ℝ) * h := by
    rw [Nat.cast_mul, mul_assoc 2]
  rw [scale, Flex.compile_signed, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [combine_apply, Flex.compile_signed]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P W)
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (p : Fin B → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (step : ∀ i j b, p i j.val b = (D i j b).prob S 0 ∧
      p i (j.val+1) b = (D i j b).prob S h)
    (last : ∀ i, diff (p i L) = 0)

include root step last

theorem derived_signed :
    (∑ i, diff (p i 0)) = 2 * (B : ℝ) * L * h *
      (diff (Flex.testH (combine D) S) + diff (Flex.testE (combine D) S)) := by
  rw [mul_add, Flex.testH, Flex.testE, Flex.nike, Flex.se,
    derived_rate, derived_rate, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add]
  exact Flex.signed (D i) S (p i) root (step i) (last i)

theorem derived_bound :
    |∑ i, diff (p i 0)| ≤ 2 * (B : ℝ) * L * h *
      (|diff (Flex.testH (combine D) S)| + |diff (Flex.testE (combine D) S)|) := by
  rw [derived_signed D S p root step last, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (B : ℝ) * L * h)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Derived

end Proofs.BeeKEM.Security.Live.AllowedTargets
