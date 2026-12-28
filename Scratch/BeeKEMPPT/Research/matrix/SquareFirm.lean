import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

def Firm (P : Matrix I I ℝ) : Prop :=
  ∀ x, (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x)

theorem projection_firm (P : Matrix I I ℝ) (symm : Pᵀ = P) (idem : P*P = P) :
    Firm P := by
  intro x
  have h : (P *ᵥ x) ᵥ* P = x ᵥ* P := by
    rw [← vecMul_transpose, vecMul_vecMul, symm, idem]
  rw [dotProduct_mulVec, h, ← dotProduct_mulVec]

variable [DecidableEq I] [DecidableEq J]

theorem column_sq {P : Matrix I I ℝ} (h : Firm P) (i : I) :
    ∑ j, (P j i)^2 ≤ P i i := by
  have e : P *ᵥ Pi.single i 1 = fun j ↦ P j i := by
    funext j
    change P j ⬝ᵥ Pi.single i (1:ℝ) = P j i
    rw [dotProduct_single, mul_one]
  have t := h (Pi.single i 1)
  rw [e, single_dotProduct, one_mul] at t
  simpa only [dotProduct, sq] using t

theorem diagonal_bounds {P : Matrix I I ℝ} (h : Firm P) (i : I) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have le : (P i i)^2 ≤ P i i :=
    (single_le_sum (f := fun j ↦ (P j i)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans
      (column_sq h i)
  exact ⟨(sq_nonneg _).trans le, by nlinarith [sq_nonneg (P i i - 1)]⟩

private theorem one_off (p y d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) :
    (p - d*y)^2 ≤ y^2 + 2*(p^2-y*p) := by
  have h := mul_nonneg (mul_nonneg hd.1 (sub_nonneg.mpr hd.2)) (sq_nonneg y)
  nlinarith [sq_nonneg (p - (1-d)*y)]

theorem off_diagonal {P : Matrix I I ℝ} (h : Firm P) (y : I → ℝ) :
    ∑ i, (((P - diagonal P.diag) *ᵥ y) i)^2 ≤ ∑ i, (y i)^2 := by
  have aux (i : I) : (((P - diagonal P.diag) *ᵥ y) i)^2 ≤
      (y i)^2 + 2 * (((P *ᵥ y) i)^2 - y i * (P *ᵥ y) i) := by
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, diag_apply]
    exact one_off _ _ _ (diagonal_bounds h i)
  refine (sum_le_sum (s := univ) fun i _ ↦ aux i).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  have h₀ : (∑ i, ((P *ᵥ y) i)^2) ≤ ∑ i, y i * (P *ᵥ y) i := by
    simpa only [dotProduct, sq] using h y
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h₀))

def gram (C : Matrix I J ℝ) (l : ℝ) := Cᵀ*C + l • (1 : Matrix J J ℝ)
def rows (C : Matrix I J ℝ) (l : ℝ) := C * (gram C l)⁻¹ * Cᵀ
def cols (C : Matrix I J ℝ) (l : ℝ) := rows Cᵀ l

omit [DecidableEq I] in
theorem gram_unit (C : Matrix I J ℝ) {l : ℝ} (hl : 0 < l) : IsUnit (gram C l).det := by
  have sem : (Cᵀ*C).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self C
  have pos : (gram C l).PosDef := by
    rw [gram, add_comm]
    exact (PosDef.one.smul hl).add_posSemidef sem
  exact isUnit_iff_ne_zero.mpr pos.det_pos.ne'

omit [DecidableEq I] in
theorem rows_firm (C : Matrix I J ℝ) {l : ℝ} (hl : 0 < l) : Firm (rows C l) := by
  intro x
  let u := (gram C l)⁻¹ *ᵥ (Cᵀ *ᵥ x)
  have he : gram C l *ᵥ u = Cᵀ *ᵥ x := by
    unfold u
    rw [mulVec_mulVec, mul_nonsing_inv _ (gram_unit C hl), one_mulVec]
  have hp : rows C l *ᵥ x = C *ᵥ u := by
    rw [rows, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hp, dotProduct_mulVec x, ← mulVec_transpose, ← he, gram, add_mulVec, smul_mulVec,
    one_mulVec, add_dotProduct, smul_dotProduct, ← mulVec_mulVec, mulVec_transpose,
    ← dotProduct_mulVec, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hl.le (sum_nonneg fun _ _ ↦ mul_self_nonneg _))

omit [DecidableEq J] in
theorem cols_firm (C : Matrix I J ℝ) {l : ℝ} (hl : 0 < l) : Firm (cols C l) :=
  rows_firm Cᵀ hl

end Proofs.BeeKEM.Security.SquarePrediction
