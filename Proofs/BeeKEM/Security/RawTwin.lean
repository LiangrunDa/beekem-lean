module

public import Proofs.BeeKEM.Security.RawBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory Batch.Path Finset
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W B : Type} {n h N Q : Nat} (D : Grid P W n h N Q)

theorem twin_apply (i j : Fin Q) : twin D (finProdFinEquiv (i,j)) = D i j := by
  simp [twin]

theorem sum_twin (f : Fin (Q*Q) → ℝ) :
    ∑ l, f l = ∑ i : Fin Q, ∑ j : Fin Q, f (finProdFinEquiv (i,j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

theorem twin_rate (f : Delivery P W n h N → Fin h → B) (H : B → Bool → ℝ) :
    2 * (Q : ℝ) * Q * h * diff ((compile (twin D) f).prob H) =
      ∑ i, 2 * (Q : ℝ) * h * diff ((compile (D i) f).prob H) := by
  have cast : 2 * (Q : ℝ) * Q * h = 2 * ((Q*Q : Nat) : ℝ) * h := by
    rw [Nat.cast_mul, mul_assoc 2]
  rw [cast, compile_signed, sum_twin]
  simp only [twin_apply, compile_signed]

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (p : Fin Q → Nat → Bool → ℝ) (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : ∀ i j b, (D i j b).Aligned)
    (step : ∀ i j b, p i j.val b = (D i j b).prob S 0 ∧
      p i (j.val+1) b = (D i j b).prob S h)
    (last : ∀ i, diff (p i Q) = 0)

include root align step in
theorem twin_prefix :
    (∑ i, (diff (p i 0) - diff (p i Q))) =
      2 * (Q : ℝ) * Q * h * (diff (testH (twin D) S) + diff (testE (twin D) S) + diff (testOut (twin D) S)) := by
  rw [mul_add, mul_add, testH, testE, testOut, nike, se, output, twin_rate, twin_rate,
    twin_rate, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, ← mul_add]
  exact signed_prefix (D i) S (p i) root (align i) (step i)

include root align step last in
theorem twin_signed :
    (∑ i, diff (p i 0)) =
      2 * (Q : ℝ) * Q * h * (diff (testH (twin D) S) + diff (testE (twin D) S) + diff (testOut (twin D) S)) := by
  simpa only [last, sub_zero] using twin_prefix D S p root align step

include root align step last in
theorem twin_bound :
    |∑ i, diff (p i 0)| ≤
      2 * (Q : ℝ) * Q * h * (|diff (testH (twin D) S)| + |diff (testE (twin D) S)| + |diff (testOut (twin D) S)|) := by
  rw [twin_signed D S p root align step last, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (Q : ℝ) * Q * h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Proofs.BeeKEM.Security.Raw
