import Scratch.BeeKEMPPT.Research.matrix.SquareEnergy
import Scratch.BeeKEMPPT.Research.moments.Anchor

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset ConditionalAnchors
open scoped Matrix RealInnerProductSpace

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ)

def orth := Matrix.of fun i j ↦ projCol C j i

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem orth_symm : (orth C)ᵀ = orth C := by
  have e (i j : J) : projCol C i j = ⟪projCol C j, projCol C i⟫ := by
    have h := Submodule.starProjection_inner_eq_zero
      (EuclideanSpace.basisFun J ℝ j) (projCol C i) ((rowSpan C).starProjection_apply_mem _)
    rw [inner_sub_left, EuclideanSpace.basisFun_inner] at h
    exact sub_eq_zero.mp h
  ext i j
  change projCol C i j = projCol C j i
  rw [e i j, e j i, real_inner_comm]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem orth_fix : C * orth C = C := by
  ext i j
  rw [Matrix.mul_apply]
  exact (sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (row_identity C j i)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem left_fix : orth Cᵀ * C = C := by
  have h := congrArg Matrix.transpose (orth_fix Cᵀ)
  rwa [transpose_mul, transpose_transpose, orth_symm] at h

omit [DecidableEq I] [DecidableEq J] in
theorem orth_factor : ∃ Y : Matrix J I ℝ, orth C = Y*C := by
  have h (i : J) : projCol C i ∈ rowSpan C := (rowSpan C).starProjection_apply_mem _
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h i)
  refine ⟨Matrix.of c, ?_⟩
  rw [← orth_symm C]
  ext i j
  have e := congrArg (fun x : EuclideanSpace ℝ J ↦ WithLp.ofLp x j) (hc i)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at e
  exact e.symm

omit [DecidableEq I] [DecidableEq J] in
theorem orth_idem : orth C * orth C = orth C := by
  obtain ⟨Y,h⟩ := orth_factor C
  calc
    _ = Y*C*orth C := by rw [← h]
    _ = _ := by rw [Matrix.mul_assoc, orth_fix, ← h]

omit [DecidableEq I] [DecidableEq J] in
theorem orth_firm : Firm (orth C) :=
  projection_firm _ (orth_symm C) (orth_idem C)

omit [DecidableEq I] [DecidableEq J] in
theorem orth_traces : (orth Cᵀ).trace = (orth C).trace := by
  obtain ⟨Y,h⟩ := orth_factor C
  obtain ⟨Z,g⟩ := orth_factor Cᵀ
  have hg : orth Cᵀ = C*Zᵀ := by
    have h' := congrArg Matrix.transpose g
    rwa [orth_symm, transpose_mul, transpose_transpose] at h'
  calc
    _ = (C*Y*orth Cᵀ).trace := by
      rw [hg, ← Matrix.mul_assoc, Matrix.mul_assoc C Y, ← h, orth_fix]
    _ = (orth Cᵀ*(C*Y)).trace := trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc, left_fix, trace_mul_comm, ← h]

theorem orth_mono (i : I) (j : J) : orth (remove C i) j j ≤ orth C j j := by
  let B := remove C i
  have fixed : B * orth C = B := by
    ext r k
    exact congrArg (fun W : Matrix I J ℝ ↦ W r k) (orth_fix C)
  have qp : orth B * orth C = orth B := by
    obtain ⟨Y,h⟩ := orth_factor B
    rw [h, Matrix.mul_assoc, fixed]
  have pq : orth C * orth B = orth B := by
    have h := congrArg Matrix.transpose qp
    rwa [transpose_mul, orth_symm, orth_symm] at h
  have sym : (orth C - orth B)ᵀ = orth C - orth B := by
    rw [transpose_sub, orth_symm, orth_symm]
  have idem : (orth C - orth B)*(orth C - orth B) = orth C - orth B := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, orth_idem, orth_idem, qp, pq,
      sub_self, sub_zero]
  exact sub_nonneg.mp (diagonal_bounds (projection_firm _ sym idem) j).1

omit [DecidableEq I] in

theorem orth_delete (i : I) :
    C i ᵥ* (1 - orth C) = (1 - orth Cᵀ i i) • (C i ᵥ* (1 - orth (remove C i))) := by
  let R := C * (1 - orth (remove C i))
  have keep : orth Cᵀ * R = R := by
    unfold R
    rw [← Matrix.mul_assoc, left_fix]
  have zero (r : I) (hr : r ≠ i) (k : J) : R r k = 0 := by
    have all : remove C i * (1 - orth (remove C i)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, orth_fix, sub_self]
    exact congrArg (fun P : Matrix {j // j ≠ i} J ℝ ↦ P ⟨r,hr⟩ k) all
  have term (k : J) : orth Cᵀ i i * R i k = R i k := by
    have e := congrArg (fun P : Matrix I J ℝ ↦ P i k) keep
    change (orth Cᵀ * R) i k = R i k at e
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)
      (fun r _ hr ↦ by rw [zero r hr k, mul_zero])] at e
    exact e
  rw [← Matrix.mul_apply_eq_vecMul C, ← Matrix.mul_apply_eq_vecMul C]
  change (C * (1 - orth C) : Matrix I J ℝ) i = (1 - orth Cᵀ i i) • R i
  rw [Matrix.mul_sub, Matrix.mul_one, orth_fix, sub_self]
  funext k
  rw [Pi.smul_apply, smul_eq_mul, sub_mul, one_mul, term, sub_self]
  rfl

end Proofs.BeeKEM.Security.SquarePrediction
