import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BeeKEM.Research.Late

open Finset

private theorem halfSum (b : ℕ) :
    ∑ k ∈ range b, (1 / 2 : ℝ) ^ k / 2 = 1 - (1 / 2 : ℝ) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private theorem quarterSum (b : ℕ) :
    ∑ k ∈ range b, ((1 / 2 : ℝ) ^ k) ^ 2 / 4 = (1 - ((1 / 2 : ℝ) ^ b) ^ 2) / 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem prefixEnergy (b : ℕ) (d W : ℝ) :
    let z := (1 / 2 : ℝ) ^ b
    (∑ k ∈ range b, (((1 / 2 : ℝ) ^ k) ^ 2 / 4 * d ^ 2 +
      ((1 - z) * ((1 / 2 : ℝ) ^ k / 2) - ((1 / 2 : ℝ) ^ k) ^ 2 / 4) * W)) =
    ((1 - z) * d) ^ 2 / 3 +
      2 / 3 * ((1 - z) * ((1 - 2 * z) * W) + z * (1 - z) * d ^ 2) := by
  dsimp
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ← mul_sum,
    halfSum, quarterSum]
  ring

private theorem centerBound (x y l : ℝ) (hx : |x| ≤ 1) (hl : |l| ≤ 1) :
    x ^ 2 ≤ (x - l * y) ^ 2 + 2 * |y| := by
  have h : x * (l * y) ≤ |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hx).trans
      (mul_le_of_le_one_left (abs_nonneg _) hl)
  nlinarith [sq_nonneg (l * y)]

variable {ι : Type} [Fintype ι]

theorem pairedProjection (p X Y : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hx : ∀ i, |X i| ≤ 1) (hy : ∀ i, |Y i| = Y i ^ 2) :
    (∑ i, p i * X i) ^ 2 ≤
      (∑ i, p i * X i ^ 2) - (∑ i, p i * (X i * Y i)) ^ 2 / (∑ i, p i * Y i ^ 2) +
        2 * |∑ i, p i * Y i| := by
  let c := ∑ i, p i * (X i * Y i)
  let q := ∑ i, p i * Y i ^ 2
  let l := c / q
  have hc : |c| ≤ q := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hp i), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans_eq (hy i)) (hp i)
  have hl : |l| ≤ 1 := by
    have hq := (abs_nonneg _).trans hc
    rcases hq.eq_or_lt with hz | hz
    · simp [l, ← hz]
    · rw [show l = c / q from rfl, abs_div, abs_of_pos hz, div_le_iff₀ hz, one_mul]
      exact hc
  have hm : |∑ i, p i * X i| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hs.le)
    intro i _
    rw [abs_mul, abs_of_nonneg (hp i)]
    exact mul_le_of_le_one_right (hp i) (hx i)
  have hsq : (∑ i, p i * (X i - l * Y i)) ^ 2 ≤ ∑ i, p i * (X i - l * Y i) ^ 2 := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (f := p) (g := fun i ↦
        p i * (X i - l * Y i) ^ 2) univ (fun i _ ↦ hp i)
        (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)) (fun i _ ↦ le_of_eq (by ring))).trans_eq ?_
    rw [hs, one_mul]
  have hexp : (∑ i, p i * (X i - l * Y i) ^ 2) = (∑ i, p i * X i ^ 2) - c ^ 2 / q := by
    calc
      _ = ∑ i, (p i * X i ^ 2 - (2 * l) * (p i * (X i * Y i)) +
          l ^ 2 * (p i * Y i ^ 2)) := sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i, p i * X i ^ 2) - (2 * l) * c + l ^ 2 * q := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      _ = _ := by
        by_cases hq : q = 0
        · simp [l, hq]
        · unfold l
          field_simp
          ring
  have heq : (∑ i, p i * (X i - l * Y i)) = (∑ i, p i * X i) - l * ∑ i, p i * Y i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [heq, hexp] at hsq
  exact (centerBound _ (∑ i, p i * Y i) _ hm hl).trans (add_le_add_left hsq _)

end BeeKEM.Research.Late

#print axioms BeeKEM.Research.Late.prefixEnergy
#print axioms BeeKEM.Research.Late.pairedProjection
