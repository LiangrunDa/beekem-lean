import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite inequalities for adaptive prediction and a common baseline in SQUARE_REVIEW.md. -/

namespace SquareReview

open Finset
open scoped RealInnerProductSpace

/-- Comparison to a fit selected after seeing the new point. The two fits
use the same anchor coefficients r, with no bound on the fitting parameters. -/
theorem paired {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z p w r : E) (y L : ℝ) (hr : ‖r‖ ≤ L) (hp : ‖z - p‖ ≤ ‖z - w‖) :
    |y - ⟪p, r⟫| ≤ |y - ⟪w, r⟫| + 2 * L * ‖z - w‖ := by
  have hw : ‖w - p‖ ≤ 2 * ‖z - w‖ := by
    have h := norm_add_le (w - z) (z - p)
    rw [sub_add_sub_cancel, norm_sub_rev w z] at h
    linarith
  calc
    _ ≤ |y - ⟪w, r⟫| + |⟪w - p, r⟫| := by
      rw [inner_sub_left]
      simpa only [sub_add_sub_cancel] using
        abs_add_le (y - ⟪w, r⟫) (⟪w, r⟫ - ⟪p, r⟫)
    _ ≤ |y - ⟪w, r⟫| + 2 * ‖z - w‖ * L := by
      exact add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hw hr (norm_nonneg _) (by positivity)))
    _ = _ := by ring

private theorem four_sq (a b c d : ℝ) :
    (a + b - c - d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d),
    sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]

/-- A common baseline may have large energy. Its contribution to the bound
is the signed second moment of its residual under the same predictor. -/
theorem pointwise (pos : Bool) (D e H h W V R : ℝ)
    (hD : D^2 ≤ 1) (hzero : pos = false → D = 0)
    (hH : H ∈ Set.Icc (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (hR : R = (1 - h) * D + W + V) (he : e = (1 - H) * R) :
    D^2 ≤ 4 * (e^2 + H + h) + 8 * V^2 + 8 * (if pos then 0 else R^2) +
      4 * (if pos then W^2 else -(W^2)) := by
  rcases hH with ⟨hH₀, hH₁⟩
  rcases hh with ⟨hh₀, hh₁⟩
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hzero rfl] at hR ⊢
    simp only [mul_zero, zero_add] at hR
    rw [hR]
    nlinarith [sq_nonneg e, sq_nonneg (W + 2 * V)]
  · simp only [↓reduceIte]
    let u := H + (1 - H) * h
    have hu₀ : 0 ≤ u := add_nonneg hH₀ (mul_nonneg (sub_nonneg.mpr hH₁) hh₀)
    have hu₁ : u ≤ 1 := by
      dsimp [u]
      nlinarith [mul_nonneg (sub_nonneg.mpr hH₁) (sub_nonneg.mpr hh₁)]
    have hu : u ≤ H + h := by
      dsimp [u]
      nlinarith
    have hdu : (u * D)^2 ≤ H + h := by
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg u) hD).trans
        ((show u ^ 2 ≤ u by rw [sq]; exact mul_le_of_le_one_right hu₀ hu₁).trans hu)
    have hm (x : ℝ) : ((1 - H) * x)^2 ≤ x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg x)
        ((show (1 - H)^2 ≤ 1 - H by nlinarith).trans
          (sub_le_self _ hH₀))
    have hid : e + u * D - (1 - H) * W - (1 - H) * V = D := by
      rw [he, hR]
      dsimp [u]
      ring
    have hsq := four_sq e (u * D) ((1 - H) * W) ((1 - H) * V)
    rw [hid] at hsq
    linarith [hm W, hm V, sq_nonneg V]

/-- Averaging the pointwise estimate. The weights need not be normalized. -/
theorem average {I : Type*} [Fintype I] (p : I → ℝ) (pos : I → Bool)
    (D e H h W V R : I → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hD : ∀ i, D i ^ 2 ≤ 1) (hzero : ∀ i, pos i = false → D i = 0)
    (hH : ∀ i, H i ∈ Set.Icc (0:ℝ) 1) (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (hR : ∀ i, R i = (1 - h i) * D i + W i + V i)
    (he : ∀ i, e i = (1 - H i) * R i) :
    (∑ i, p i * D i ^ 2) ≤
      4 * ((∑ i, p i * e i ^ 2) + (∑ i, p i * H i) + ∑ i, p i * h i) +
      8 * (∑ i, p i * V i ^ 2) +
      8 * (∑ i, p i * (if pos i then 0 else R i ^ 2)) +
      4 * (∑ i, p i * (if pos i then W i ^ 2 else -(W i ^ 2))) := by
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left
    (pointwise _ _ _ _ _ _ _ _ (hD i) (hzero i) (hH i) (hh i) (hR i) (he i)) (hp i)).trans ?_
  apply le_of_eq
  ring

/-- Stability of normalized scores under deletion of one row. -/
theorem compare_weights {K : Type*} [Fintype K] (w u : K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hs : 0 < ∑ k, w k)
    (hl : ∀ k, w k ≤ u k) (hu : ∀ k, u k ≤ 2 * w k) (k : K) :
    u k / (∑ l, u l) ≤ 2 * (w k / ∑ l, w l) := by
  have h : (∑ l, w l) ≤ ∑ l, u l := sum_le_sum fun l _ ↦ hl l
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right (hu k) (hs.le.trans h)).trans
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hw k)) hs h

/-- An aggregate bound for a single full table remains valid when each row
uses its own computable mixture of candidates, at a cost of a factor two. -/
theorem weighted_cost {I K : Type*} [Fintype I] [Fintype K]
    (q : K → ℝ) (r X : I → K → ℝ) (s : K → ℝ) (c : ℝ)
    (hq : ∀ k, 0 ≤ q k) (hr : ∀ i k, r i k ≤ 2 * q k)
    (hx : ∀ i k, 0 ≤ X i k) (hs : ∀ k, ∑ i, X i k ≤ c * s k) :
    ∑ i, ∑ k, r i k * X i k ≤ 2 * c * ∑ k, q k * s k := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  calc
    _ ≤ ∑ i, (2 * q k) * X i k :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hr i k) (hx i k)
    _ = (2 * q k) * ∑ i, X i k := (mul_sum _ _ _).symm
    _ ≤ (2 * q k) * (c * s k) :=
      mul_le_mul_of_nonneg_left (hs k) (mul_nonneg (by norm_num) (hq k))
    _ = _ := by ring

/-- The posterior cost is within one plus the log prior cost of every
candidate. The relation q/p = Z * 2^a is exactly the normalized dyadic rule. -/
theorem prior_cost {K : Type*} [Fintype K] (q p s : K → ℝ) (a : K → ℕ) (Z : ℝ)
    (hq : ∀ k, 0 < q k) (hp : ∀ k, 0 < p k)
    (hqn : ∑ k, q k = 1) (hpn : ∑ k, p k = 1) (hZ : 0 < Z)
    (ha : ∀ k, (a k : ℝ) ≤ s k) (hb : ∀ k, s k ≤ (a k : ℝ) + 1)
    (hpost : ∀ k, q k / p k = Z * 2 ^ a k) (k : K) :
    (∑ i, p i * s i) ≤ 1 + s k - Real.log (q k) / Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog (i : K) : Real.log (q i / p i) =
      Real.log Z + (a i : ℝ) * Real.log 2 := by
    rw [hpost, Real.log_mul hZ.ne' (by positivity), Real.log_pow]
  have h : (∑ i, p i * (Real.log Z + (a i : ℝ) * Real.log 2)) ≤
      ∑ i, (q i - p i) := by
    apply sum_le_sum
    intro i _
    rw [← hlog i]
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul,
    sum_sub_distrib, hpn, hqn, one_mul, sub_self] at h
  have he : ∑ i, p i * s i ≤ (∑ i, p i * (a i : ℝ)) + 1 := by
    calc
      _ ≤ ∑ i, p i * ((a i : ℝ) + 1) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hp i).le
      _ = _ := by simp [mul_add, sum_add_distrib, hpn]
  have hpk : p k ≤ 1 := hpn ▸ single_le_sum (fun i _ ↦ (hp i).le) (mem_univ k)
  have hlow : Real.log (q k) ≤ Real.log Z + (a k : ℝ) * Real.log 2 := by
    rw [← hlog]
    exact Real.log_le_log (hq k)
      ((le_div_iff₀ (hp k)).mpr (mul_le_of_le_one_right (hq k).le hpk))
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ htwo]
  linarith [mul_le_mul_of_nonneg_right (ha k) htwo.le,
    mul_le_mul_of_nonneg_right he htwo.le]

end SquareReview
