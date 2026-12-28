import Scratch.BeeKEMPPT.Research.matrix.SquareDelete

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ) {l : ℝ}

theorem update (hl : 0 < l) (i : I) :
    let u := C i ᵥ* (gram (remove C i) l)⁻¹
    (gram (remove C i) l)⁻¹ - (gram C l)⁻¹ = (1 - rows C l i i) • vecMulVec u u := by
  dsimp only
  have sym : (gram (remove C i) l)⁻¹ *ᵥ C i = C i ᵥ* (gram (remove C i) l)⁻¹ := by
    rw [← mulVec_transpose, transpose_nonsing_inv, gram_symm]
  calc
    _ = (gram (remove C i) l)⁻¹ * (gram C l - gram (remove C i) l) * (gram C l)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ (gram_unit C hl), Matrix.mul_one,
        nonsing_inv_mul _ (gram_unit _ hl), Matrix.one_mul]
    _ = _ := by
      have diff : gram C l - gram (remove C i) l = vecMulVec (C i) (C i) := by
        rw [gram_remove, sub_sub_cancel]
      rw [diff, mul_vecMulVec, vecMulVec_mul, sym, delete_resolvent C hl i]
      ext j k
      simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring

theorem leverage_mono (hl : 0 < l) (i : I) (j : J) :
    cols (remove C i) l j j ≤ cols C l j j := by
  have hx : 0 ≤ (((gram (remove C i) l)⁻¹ - (gram C l)⁻¹) j j) := by
    rw [update C hl i, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    exact mul_nonneg (sub_nonneg.mpr (diagonal_bounds (rows_firm C hl) i).2)
      (mul_self_nonneg _)
  have a := congrArg (fun P : Matrix J J ℝ ↦ P j j) (complement C hl)
  have b := congrArg (fun P : Matrix J J ℝ ↦ P j j) (complement (remove C i) hl)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at a b hx
  linarith [mul_nonneg hl.le hx]

def residual (l : ℝ) := C * (1 - cols C l)

theorem residual_gram (hl : 0 < l) :
    (residual C l)ᵀ * residual C l = l • (cols C l - cols C l * cols C l) := by
  have times : Cᵀ*C*(1-cols C l) = l • cols C l := by
    rw [complement C hl, Matrix.mul_smul, ← cols_eq C hl]
  rw [residual, transpose_mul, transpose_sub, transpose_one, cols_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ C, times, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.one_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem trace_gram : (Cᵀ*C).trace = ∑ i, ∑ j, (C i j)^2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [sum_comm]

theorem energy (hl : 0 < l) :
    (∑ i, ∑ j, (residual C l i j)^2) = l * (cols C l - cols C l * cols C l).trace := by
  rw [← trace_gram, residual_gram C hl, trace_smul, smul_eq_mul]

theorem energy_le (hl : 0 < l) :
    (∑ i, ∑ j, (residual C l i j)^2) ≤ l * (cols C l).trace := by
  have h : 0 ≤ (cols C l * cols C l).trace := by
    have aux := trace_gram (cols C l)
    rw [cols_symm] at aux
    rw [aux]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [energy C hl, trace_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ h) hl.le

theorem diag_energy_le (M : Matrix I I ℝ) (hl : 0 < l) :
    (∑ i, (residual M l i i)^2) ≤ l * (cols M l).trace :=
  (sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ (residual M l i j)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans (energy_le M hl)

end Proofs.BeeKEM.Security.SquarePrediction
