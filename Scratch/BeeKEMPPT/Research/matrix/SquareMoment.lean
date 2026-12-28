import Scratch.BeeKEMPPT.Research.matrix.SquarePrediction
import Mathlib.Algebra.Order.BigOperators.Expect

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix BigOperators

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] {l : ℝ}

theorem pointwise (M : Matrix I I ℝ) (hl : 0 ≤ l) (i : I) (hM : |M i i| ≤ 1) :
    |M i i - T M l i| ≤ |gap M l i i| + smallDiag M l i + H M l i +
      H M l i * |T M l i| := by
  have hi : 0 ≤ H M l i ∧ H M l i ≤ 1 := diagonal_bounds (project_firm Mᵀ hl) i
  have hd : 0 ≤ smallDiag M l i := (diagonal_bounds (project_firm (remove M i) hl) i).1
  have base : |(1-H M l i) * smallDiag M l i * M i i| ≤ smallDiag M l i := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hi.2) hd)]
    exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hi.2) hd) hM).trans
      (mul_le_of_le_one_left hd (sub_le_self _ hi.1))
  have tail : |H M l i * (M i i - T M l i)| ≤ H M l i + H M l i * |T M l i| := by
    rw [abs_mul, abs_of_nonneg hi.1]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hM le_rfl)) hi.1).trans_eq ?_
    rw [mul_add, mul_one]
  rw [decompose M hl i, add_assoc (|gap M l i i| + _)]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl base)) tail)

variable (X : Ω → Matrix I I ℝ)

def dimension (l : ℝ) := 𝔼 w, 𝔼 i, project (X w) l i i

def second (l : ℝ) := 𝔼 w, 𝔼 i, (T (X w) l i)^2

theorem dimension_trace (l : ℝ) :
    dimension X l = 𝔼 w, (project (X w) l).trace / (Fintype.card I : ℝ) := by
  refine expect_congr rfl fun _ _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]
  rfl

theorem mean_H (hl : 0 ≤ l) : (𝔼 w, 𝔼 i, H (X w) l i) = dimension X l := by
  rw [dimension_trace]
  refine expect_congr rfl fun w _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, ← project_traces (X w) hl]
  rfl

theorem mean_H_sq (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, (H (X w) l i)^2) ≤ dimension X l := by
  rw [← mean_H X hl]
  refine expect_le_expect fun w _ ↦ expect_le_expect fun i _ ↦ ?_
  have hi := diagonal_bounds (project_firm (X w)ᵀ hl) i
  rw [sq]
  exact mul_le_of_le_one_right hi.1 hi.2

theorem mean_small (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, smallDiag (X w) l i) ≤ dimension X l :=
  expect_le_expect fun w _ ↦ expect_le_expect fun i _ ↦ project_mono (X w) hl i i

theorem mean_gap_sq (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, (gap (X w) l i i)^2) ≤ l * dimension X l := by
  rw [dimension_trace, mul_expect]
  refine expect_le_expect fun w _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (diag_gap (X w) hl) (Nat.cast_nonneg _)

omit [DecidableEq I] in
private theorem cauchy (f g : Ω → I → ℝ) :
    (𝔼 w, 𝔼 i, f w i * g w i)^2 ≤ (𝔼 w, 𝔼 i, (f w i)^2) * 𝔼 w, 𝔼 i, (g w i)^2 := by
  simpa only [← univ_product_univ, expect_product] using
    expect_mul_sq_le_sq_mul_sq (univ : Finset (Ω × I)) (fun p ↦ f p.1 p.2) (fun p ↦ g p.1 p.2)

theorem mean_gap [Nonempty I] [Nonempty Ω] (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, |gap (X w) l i i|) ≤ Real.sqrt (l * dimension X l) := by
  have h := cauchy (fun w i ↦ |gap (X w) l i i|) (fun _ _ ↦ (1:ℝ))
  simp only [mul_one, one_pow, Fintype.expect_one, sq_abs] at h
  exact Real.le_sqrt_of_sq_le (h.trans (mean_gap_sq X hl))

theorem weighted_prediction (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, H (X w) l i * |T (X w) l i|) ≤ Real.sqrt (dimension X l * second X l) := by
  have h := cauchy (fun w i ↦ H (X w) l i) (fun w i ↦ |T (X w) l i|)
  simp only [sq_abs] at h
  exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_right (mean_H_sq X hl)
    (expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)))

theorem signed_bound [Nonempty I] [Nonempty Ω] (hl : 0 ≤ l) (sign : Ω → I → ℝ)
    (hs : ∀ w i, |sign w i| ≤ 1) (hx : ∀ w i, |X w i i| ≤ 1) :
    |𝔼 w, 𝔼 i, sign w i * X w i i| ≤ |𝔼 w, 𝔼 i, sign w i * T (X w) l i| +
      Real.sqrt (l * dimension X l) + 2 * dimension X l +
      Real.sqrt (dimension X l * second X l) := by
  have le : |(𝔼 w, 𝔼 i, sign w i * X w i i) - (𝔼 w, 𝔼 i, sign w i * T (X w) l i)| ≤
      𝔼 w, 𝔼 i, (|gap (X w) l i i| + smallDiag (X w) l i + H (X w) l i +
        H (X w) l i * |T (X w) l i|) := by
    simp only [← expect_sub_distrib, ← mul_sub]
    refine (abs_expect_le _ _).trans (expect_le_expect fun w _ ↦ ?_)
    refine (abs_expect_le _ _).trans (expect_le_expect fun i _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs w i)).trans
      (pointwise (X w) hl i (hx w i))
  simp only [expect_add_distrib, mean_H X hl] at le
  have tri := abs_sub_le (𝔼 w, 𝔼 i, sign w i * X w i i) (𝔼 w, 𝔼 i, sign w i * T (X w) l i) 0
  simp only [sub_zero] at tri
  linarith [mean_gap X hl, mean_small X hl, weighted_prediction X hl]

end Proofs.BeeKEM.Security.SquarePrediction
