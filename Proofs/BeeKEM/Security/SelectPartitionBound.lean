module

public import Proofs.BeeKEM.Security.LiveAllowedTargets
public import Proofs.BeeKEM.Security.SelectPartition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory Batch.Path AllowedTargets

variable {P : Suite} {W : Type} {n h N Q L : Nat}

def grouped {α : Type} (D : Fin Q → Fin L → Fin Q → α) : Fin (Q*L*Q) → α :=
  combine (combine D)

theorem grouped_apply {α : Type} (D : Fin Q → Fin L → Fin Q → α)
    (i : Fin Q) (r : Fin L) (j : Fin Q) :
    grouped D (finProdFinEquiv (finProdFinEquiv (i,r),j)) = D i r j := by
  rw [grouped, combine_apply, combine_apply]

theorem grouped_sum (p : Fin Q → Fin L → Nat → Bool → ℝ) :
    ∑ i, ∑ r, diff (p i r 0) = ∑ l, diff (combine p l 0) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun l ↦ diff (combine p l 0)), Fintype.sum_prod_type]
  simp only [combine_apply]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

section Raw

variable (D : Fin Q → Fin L → Raw.Cells P W n h N Q) (S : Sources P W)
    (p : Fin Q → Fin L → Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : ∀ i r j b, (D i r j b).Aligned)
    (step : ∀ i r j b, p i r j.val b = (D i r j b).prob S 0 ∧
      p i r (j.val+1) b = (D i r j b).prob S h)
    (last : ∀ i r, diff (p i r Q) = 0)

include root align step last

theorem grouped_signed :
    ∑ i, ∑ r, diff (p i r 0) = 2 * ((Q*L : Nat) : ℝ) * Q * h *
      (diff (Raw.testH (grouped D) S) + diff (Raw.testE (grouped D) S) +
        diff (Raw.testOut (grouped D) S)) := by
  rw [grouped_sum]
  exact AllowedTargets.signed (combine D) S (combine p) root
    (fun _ ↦ align _ _) (fun _ ↦ step _ _) (fun _ ↦ last _ _)

theorem grouped_bound :
    |∑ i, ∑ r, diff (p i r 0)| ≤ 2 * ((Q*L : Nat) : ℝ) * Q * h *
      (|diff (Raw.testH (grouped D) S)| + |diff (Raw.testE (grouped D) S)| +
        |diff (Raw.testOut (grouped D) S)|) := by
  rw [grouped_sum]
  exact AllowedTargets.bound (combine D) S (combine p) root
    (fun _ ↦ align _ _) (fun _ ↦ step _ _) (fun _ ↦ last _ _)

end Raw

section Flex

variable (D : Fin Q → Fin L → Flex.Cells P W n h N Q) (S : Sources P W)
    (p : Fin Q → Fin L → Nat → Bool → ℝ)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (step : ∀ i r j b, p i r j.val b = (D i r j b).prob S 0 ∧
      p i r (j.val+1) b = (D i r j b).prob S h)
    (last : ∀ i r, diff (p i r Q) = 0)

include root step last

theorem grouped_derived_signed :
    ∑ i, ∑ r, diff (p i r 0) = 2 * ((Q*L : Nat) : ℝ) * Q * h *
      (diff (Flex.testH (grouped D) S) + diff (Flex.testE (grouped D) S)) := by
  rw [grouped_sum]
  exact AllowedTargets.derived_signed (combine D) S (combine p) root (fun _ ↦ step _ _) (fun _ ↦ last _ _)

theorem grouped_derived_bound :
    |∑ i, ∑ r, diff (p i r 0)| ≤ 2 * ((Q*L : Nat) : ℝ) * Q * h *
      (|diff (Flex.testH (grouped D) S)| + |diff (Flex.testE (grouped D) S)|) := by
  rw [grouped_sum]
  exact AllowedTargets.derived_bound (combine D) S (combine p) root (fun _ ↦ step _ _) (fun _ ↦ last _ _)

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select
