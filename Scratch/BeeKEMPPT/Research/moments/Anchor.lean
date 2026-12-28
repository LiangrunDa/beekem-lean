import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith

/-! Finite projection and anchor estimates from BILATERAL_TRAINING.md, Section 3. -/

namespace ConditionalAnchors

open scoped RealInnerProductSpace
open Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The row span, equipped with the Euclidean inner product in the column index. -/
def rowSpan (X : Matrix κ ι ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range fun k ↦ WithLp.toLp 2 (X k))

/-- The column of the orthogonal projection onto the row span at index i. -/
def projCol (X : Matrix κ ι ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  (rowSpan X).starProjection (EuclideanSpace.basisFun ι ℝ i)

/-- The corresponding diagonal entry. -/
def leverage (X : Matrix κ ι ℝ) (i : ι) : ℝ := projCol X i i

/-- A representation by the other columns with Euclidean coefficient norm at most one. -/
def Small (X : Matrix κ ι ℝ) (i : ι) : Prop :=
  ∃ c : ι → ℝ, (∑ j ∈ univ.erase i, (c j) ^ 2) ≤ 1 ∧
    ∀ k, ∑ j ∈ univ.erase i, c j * X k j = X k i

omit [DecidableEq ι] in
theorem sum_sq_projCol (X : Matrix κ ι ℝ) (i : ι) :
    ∑ j, (projCol X i j) ^ 2 = leverage X i := by
  have h := Submodule.starProjection_inner_eq_zero
    (EuclideanSpace.basisFun ι ℝ i) (projCol X i)
    ((rowSpan X).starProjection_apply_mem _)
  rw [inner_sub_left, EuclideanSpace.basisFun_inner] at h
  rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq]
  exact (sub_eq_zero.mp h).symm

omit [DecidableEq ι] in
theorem row_identity (X : Matrix κ ι ℝ) (i : ι) (k : κ) :
    ∑ j, projCol X i j * X k j = X k i := by
  have hm : WithLp.toLp 2 (X k) ∈ rowSpan X :=
    Submodule.subset_span (Set.mem_range_self k)
  have h := Submodule.starProjection_inner_eq_zero
    (EuclideanSpace.basisFun ι ℝ i) (WithLp.toLp 2 (X k)) hm
  rw [inner_sub_left, EuclideanSpace.basisFun_inner] at h
  simpa [PiLp.inner_apply, Real.inner_apply, mul_comm, projCol] using (sub_eq_zero.mp h).symm

/-- An explicit bounded representation is obtained from the off-diagonal entries. -/
theorem small_of_leverage_le (X : Matrix κ ι ℝ) (i : ι) (h : leverage X i ≤ 1 / 2) :
    Small X i := by
  have hpos : 0 < 1 - leverage X i := by linarith
  refine ⟨fun j ↦ projCol X i j / (1 - leverage X i), ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, sum_erase_eq_sub (mem_univ i), sum_sq_projCol]
    rw [← sub_div]
    apply (div_le_iff₀ (pow_pos hpos 2)).mpr
    change leverage X i - (leverage X i) ^ 2 ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos.le]
  · intro k
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sum_erase_eq_sub (mem_univ i), row_identity]
    rw [← sub_div]
    apply (div_eq_iff hpos.ne').mpr
    unfold leverage
    ring

theorem half_lt_leverage_of_not_small (X : Matrix κ ι ℝ) (i : ι) (h : ¬ Small X i) :
    1 / 2 < leverage X i :=
  lt_of_not_ge fun hle ↦ h (small_of_leverage_le X i hle)

/-- The half-threshold is exact, with equality on the good side. -/
theorem small_iff (X : Matrix κ ι ℝ) (i : ι) : Small X i ↔ leverage X i ≤ 1 / 2 := by
  refine ⟨?_, small_of_leverage_le X i⟩
  rintro ⟨c, hn, hc⟩
  have hs (v : EuclideanSpace ℝ ι) (hv : v ∈ rowSpan X) :
      ∑ j ∈ univ.erase i, c j * v j = v i := by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨k, rfl⟩ := h
      exact hc k
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add, sum_add_distrib, ha, hb]
    | smul r v _ h =>
      simp only [PiLp.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (c _) r]
      rw [← Finset.mul_sum, h]
  have hp := hs (projCol X i) ((rowSpan X).starProjection_apply_mem _)
  have h := (sum_mul_sq_le_sq_mul_sq (univ.erase i) c (projCol X i)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) hn)
  rw [hp, sum_erase_eq_sub (mem_univ i), sum_sq_projCol] at h
  change leverage X i ^ 2 ≤ leverage X i - leverage X i ^ 2 at h
  nlinarith [sq_nonneg (leverage X i - 1 / 2)]

theorem sum_leverage (X : Matrix κ ι ℝ) :
    ∑ i, leverage X i = (Module.finrank ℝ (rowSpan X) : ℝ) := by
  let P := (rowSpan X).starProjection.toLinearMap
  have h : LinearMap.IsProj (rowSpan X) P :=
    ⟨(rowSpan X).starProjection_apply_mem,
     fun _ hm ↦ Submodule.starProjection_eq_self_iff.mpr hm⟩
  rw [← h.trace, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- The bound applies to any set of bad columns, including all of them. -/
theorem bad_columns_le [Fintype κ] (X : Matrix κ ι ℝ) (B : Finset ι)
    (hB : ∀ i ∈ B, ¬ Small X i) : B.card ≤ 2 * Fintype.card κ := by
  have hsum : (B.card : ℝ) * (1 / 2) ≤ (Fintype.card κ : ℝ) := by
    calc
      _ = ∑ _i ∈ B, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ i ∈ B, leverage X i :=
        sum_le_sum fun i hi ↦ (half_lt_leverage_of_not_small X i (hB i hi)).le
      _ ≤ ∑ i, leverage X i := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ B)
        intro i _ _
        rw [← sum_sq_projCol]
        exact sum_nonneg fun _ _ ↦ sq_nonneg _
      _ = (Module.finrank ℝ (rowSpan X) : ℝ) := sum_leverage X
      _ ≤ _ := by
        exact_mod_cast (finrank_range_le_card (R := ℝ) fun k ↦ WithLp.toLp 2 (X k))
  have hreal : (B.card : ℝ) ≤ 2 * (Fintype.card κ : ℝ) := by linarith
  exact_mod_cast hreal

/-- Averaging the deterministic bound. Exchangeability is used only through
the equal probability p that each position belongs to the bad set. -/
theorem exchangeable_bad_probability {Ω : Type*} [Fintype Ω] [Fintype κ]
    (μ : Ω → ℝ) (X : Ω → Matrix κ ι ℝ) (B : Ω → Finset ι) (p : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hB : ∀ x, ∀ i ∈ B x, ¬ Small (X x) i)
    (heq : ∀ i, (∑ x, if i ∈ B x then μ x else 0) = p)
    (hn : 0 < Fintype.card ι) :
    p ≤ 2 * (Fintype.card κ : ℝ) / (Fintype.card ι : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (Fintype.card ι : ℝ))).mpr
  calc
    _ = ∑ _i : ι, p := by simp [mul_comm]
    _ = ∑ i, ∑ x, if i ∈ B x then μ x else 0 := sum_congr rfl fun i _ ↦ (heq i).symm
    _ = ∑ x, (B x).card * μ x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp
    _ ≤ ∑ x, (2 * (Fintype.card κ : ℝ)) * μ x := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_right _ (hμ x)
      exact_mod_cast bad_columns_le (X x) (B x) (hB x)
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]

omit [DecidableEq ι] in
private theorem weighted_sum_swap {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (r : Ω → ι → ℝ) (a : ι → ℝ) :
    ∑ w, μ w * (∑ i, a i * r w i) = ∑ i, a i * (∑ w, μ w * r w i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (μ _) (a _)]

omit [DecidableEq ι] in
/-- The empirical step only needs an upper bound on each coordinate error.
The anchor prices a are nonnegative and may be arbitrarily large.
The representation coordinates r and r' may have either sign. -/
theorem positive_anchor_estimate {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (r : Ω → ι → ℝ) (r' : Ξ → ι → ℝ)
    (a b : ι → ℝ) (q : Ω → ℝ) (w : Ξ → ℝ) (δ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hδ : 0 ≤ δ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hq : ∀ x, q x ≤ ∑ i, a i * r x i)
    (hw : ∀ y, ∑ i, a i * r' y i ≤ w y)
    (herr : ∀ i, (∑ x, μ x * r x i) ≤ (∑ y, ν y * r' y i) + δ) :
    (∑ x, μ x * q x) ≤ (∑ y, ν y * w y) + δ * ∑ i, b i := by
  calc
    _ ≤ ∑ x, μ x * (∑ i, a i * r x i) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hq x) (hμ x)
    _ = ∑ i, a i * (∑ x, μ x * r x i) := weighted_sum_swap μ r a
    _ ≤ ∑ i, a i * ((∑ y, ν y * r' y i) + δ) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (herr i) (ha i)
    _ = (∑ y, ν y * (∑ i, a i * r' y i)) + δ * ∑ i, a i := by
      simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, weighted_sum_swap ν r' a]
      rw [mul_comm δ]
    _ ≤ _ := add_le_add (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hw y) (hν y))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hb i) hδ)

omit [DecidableEq ι] in
private theorem reconstructed_price [Fintype κ] (A : ι → κ → ℝ) (p x : κ → ℝ)
    (r : ι → ℝ) (g : Bool)
    (hr : ∀ k, ∑ i, r i * A i k = if g then x k else 0) :
    ∑ i, (∑ k, p k * A i k) * r i = if g then ∑ k, p k * x k else 0 := by
  simp_rw [mul_comm _ (r _)]
  rw [weighted_sum_swap r A p]
  cases g <;> simp [hr]

omit [DecidableEq ι] in
/-- Explicit form of the conditional estimate. A bad point has the zero reconstruction.
The feature price p is common to the two samples and has no size assumption. -/
theorem conditional_budget {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] [Fintype κ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (A : ι → κ → ℝ) (p : κ → ℝ)
    (X : Ω → κ → ℝ) (X' : Ξ → κ → ℝ) (G : Ω → Bool) (G' : Ξ → Bool)
    (r : Ω → ι → ℝ) (r' : Ξ → ι → ℝ) (Y : Ω → ℝ) (W : Ξ → ℝ) (B : ι → ℝ) (δ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hδ : 0 ≤ δ)
    (ha : ∀ i, 0 ≤ ∑ k, p k * A i k) (hb : ∀ i, (∑ k, p k * A i k) ≤ B i)
    (hY : ∀ x, Y x ≤ ∑ k, p k * X x k)
    (hW : ∀ y, 0 ≤ W y) (hX : ∀ y, (∑ k, p k * X' y k) ≤ W y)
    (hr : ∀ x k, ∑ i, r x i * A i k = if G x then X x k else 0)
    (hr' : ∀ y k, ∑ i, r' y i * A i k = if G' y then X' y k else 0)
    (herr : ∀ i, (∑ x, μ x * r x i) ≤ (∑ y, ν y * r' y i) + δ) :
    (∑ x, μ x * (if G x then Y x else 0)) ≤ (∑ y, ν y * W y) + δ * ∑ i, B i := by
  refine positive_anchor_estimate μ ν r r' _ B _ W δ hμ hν hδ ha hb ?_ ?_ herr
  · intro x
    rw [reconstructed_price A p (X x) (r x) (G x) (hr x)]
    split
    · exact hY x
    · exact le_rfl
  · intro y
    rw [reconstructed_price A p (X' y) (r' y) (G' y) (hr' y)]
    split
    · exact hX y
    · exact hW y

end

end ConditionalAnchors
