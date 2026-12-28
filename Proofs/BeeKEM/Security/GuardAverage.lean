module

public import Proofs.BeeKEM.Security.RepeatedAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open Batch.Path

variable {q : Nat}

abbrev Odds (q : Nat) := ∀ i : Slot q, Bool → Earlier i → Bool → ℝ

noncomputable def factor (q : Nat) : ℝ := 2 * ((q + 1 : Nat) : ℝ) ^ 2

theorem factor_nat (q : Nat) : factor q = ((2 * (q + 1) ^ 2 : Nat) : ℝ) := by
  simp [factor]

theorem factor_pos (q : Nat) : 0 < factor q := by
  unfold factor
  positivity

noncomputable def average (p : Odds q) (b : Bool) : ℝ :=
  (∑ i, ∑ u, ∑ r, p i u r b) / factor q

theorem average_signed (p : Odds q) :
    factor q * diff (average p) = ∑ i, ∑ u, ∑ r, diff (p i u r) := by
  unfold average diff
  rw [← sub_div, mul_div_cancel₀ _ (factor_pos q).ne']
  simp only [Finset.sum_sub_distrib]

theorem average_all (s a b c : Odds q)
    (eq : ∀ i u r, diff (s i u r) =
      4 * (diff (a i u r) + diff (b i u r)) + diff (c i u r)) :
    (∑ i, ∑ u, ∑ r, diff (s i u r)) =
      factor q * (4 * (diff (average a) + diff (average b)) + diff (average c)) := by
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← average_signed]
  ring

theorem average_bound (s a b c : Odds q)
    (eq : ∀ i u r, diff (s i u r) =
      4 * (diff (a i u r) + diff (b i u r)) + diff (c i u r)) :
    |∑ i, ∑ u, ∑ r, diff (s i u r)| ≤
      factor q * expense (average a) (average b) (average c) := by
  rw [average_all s a b c eq, abs_mul, abs_of_pos (factor_pos q)]
  apply mul_le_mul_of_nonneg_left _ (factor_pos q).le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) le_rfl

end Proofs.BeeKEM.Security.Live.Repeated.Guard
