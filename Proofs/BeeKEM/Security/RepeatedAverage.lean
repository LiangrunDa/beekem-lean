module

public import Proofs.BeeKEM.Security.RepeatedSelected
public import Proofs.BeeKEM.Security.LiveAuthorSum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

abbrev Odds (q : Nat) := Slot q → Bool → Bool → ℝ

noncomputable def average (p : Odds q) (b : Bool) : ℝ :=
  (∑ i, ∑ u, p i u b) / (2 * ((q+1 : Nat) : ℝ))

theorem average_signed (p : Odds q) :
    2 * ((q+1 : Nat) : ℝ) * diff (average p) = ∑ i, ∑ u, diff (p i u) := by
  unfold average diff
  rw [← sub_div, mul_div_cancel₀ _ (by positivity : 2 * ((q+1 : Nat) : ℝ) ≠ 0)]
  simp only [Finset.sum_sub_distrib]

theorem average_all (r a b c : Odds q)
    (eq : ∀ i u, diff (r i u) = 4 * (diff (a i u) + diff (b i u)) + diff (c i u)) :
    (∑ i, ∑ u, diff (r i u)) =
      2 * ((q+1 : Nat) : ℝ) *
        (4 * (diff (average a) + diff (average b)) + diff (average c)) := by
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← average_signed]
  ring

noncomputable def expense (a b c : Bool → ℝ) :=
  4 * (|diff a| + |diff b|) + |diff c|

theorem average_bound (r a b c : Odds q)
    (eq : ∀ i u, diff (r i u) = 4 * (diff (a i u) + diff (b i u)) + diff (c i u)) :
    |∑ i, ∑ u, diff (r i u)| ≤ 2 * ((q+1 : Nat) : ℝ) *
      expense (average a) (average b) (average c) := by
  rw [average_all r a b c eq, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ 2 * ((q+1 : Nat) : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) le_rfl

end Proofs.BeeKEM.Security.Live.Repeated
