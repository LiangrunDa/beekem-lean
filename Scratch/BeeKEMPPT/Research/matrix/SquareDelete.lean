import Scratch.BeeKEMPPT.Research.matrix.SquareFirm

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ) {l : ℝ}

def remove (i : I) := C.submatrix (fun j : {j // j ≠ i} ↦ j.1) id

omit [Fintype J] in
theorem gram_remove (i : I) :
    gram (remove C i) l = gram C l - vecMulVec (C i) (C i) := by
  ext j k
  have e : (∑ r : {r // r ≠ i}, C r j * C r k) + C i j * C i k =
      ∑ r, C r j * C r k := by
    have key := sum_erase_add (univ : Finset I) (fun r ↦ C r j * C r k) (mem_univ i)
    rw [sum_subtype (p := fun r ↦ r ≠ i) (univ.erase i) (by intro; simp)] at key
    exact key
  simp only [gram, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    transpose_apply, vecMulVec_apply, remove, submatrix_apply, id_eq]
  linarith

theorem push (hl : 0 < l) :
    (gram C l)⁻¹ * Cᵀ = Cᵀ * (gram Cᵀ l)⁻¹ := by
  have commute : gram C l * Cᵀ = Cᵀ * gram Cᵀ l := by
    simp only [gram, transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    _ = (gram C l)⁻¹ * ((Cᵀ * gram Cᵀ l) * (gram Cᵀ l)⁻¹) := by
      rw [Matrix.mul_assoc Cᵀ, mul_nonsing_inv _ (gram_unit Cᵀ hl), Matrix.mul_one]
    _ = _ := by
      rw [← commute, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ (gram_unit C hl),
        Matrix.one_mul]

theorem cols_eq (hl : 0 < l) : cols C l = Cᵀ*C*(gram C l)⁻¹ := by
  have h := push Cᵀ hl
  rw [transpose_transpose] at h
  rw [cols, rows, transpose_transpose, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

theorem complement (hl : 0 < l) : 1 - cols C l = l • (gram C l)⁻¹ := by
  have h := mul_nonsing_inv (gram C l) (gram_unit C hl)
  unfold gram at h
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  rw [sub_eq_iff_eq_add, cols_eq C hl, add_comm]
  exact h.symm

omit [DecidableEq I] [Fintype J] in
theorem gram_symm : (gram C l)ᵀ = gram C l := by
  simp only [gram, transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_one]

omit [DecidableEq I] in
theorem rows_symm : (rows C l)ᵀ = rows C l := by
  rw [rows, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    gram_symm, Matrix.mul_assoc]

omit [DecidableEq J] in
theorem cols_symm : (cols C l)ᵀ = cols C l := rows_symm Cᵀ

theorem traces (hl : 0 < l) : (rows C l).trace = (cols C l).trace := by
  rw [cols_eq C hl, rows, trace_mul_cycle]

theorem delete_resolvent (hl : 0 < l) (i : I) :
    C i ᵥ* (gram C l)⁻¹ = (1 - rows C l i i) • (C i ᵥ* (gram (remove C i) l)⁻¹) := by
  have hii : (C i ᵥ* (gram C l)⁻¹) ⬝ᵥ C i = rows C l i i := by
    rw [rows, Matrix.mul_apply, Matrix.mul_apply_eq_vecMul]
    rfl
  have h : (C i ᵥ* (gram C l)⁻¹) ᵥ* gram (remove C i) l =
      (1 - rows C l i i) • C i := by
    rw [gram_remove, vecMul_sub, vecMul_vecMulVec, hii, vecMul_vecMul,
      nonsing_inv_mul _ (gram_unit C hl), vecMul_one, sub_smul, one_smul]
  calc
    _ = ((C i ᵥ* (gram C l)⁻¹) ᵥ* gram (remove C i) l) ᵥ* (gram (remove C i) l)⁻¹ := by
      rw [vecMul_vecMul (C i ᵥ* _), mul_nonsing_inv _ (gram_unit _ hl), vecMul_one]
    _ = _ := by rw [h, smul_vecMul]

theorem delete (hl : 0 < l) (i : I) :
    C i ᵥ* (1 - cols C l) = (1 - rows C l i i) • (C i ᵥ* (1 - cols (remove C i) l)) := by
  rw [complement C hl, complement _ hl, vecMul_smul, vecMul_smul, delete_resolvent C hl i,
    smul_comm]

end Proofs.BeeKEM.Security.SquarePrediction
