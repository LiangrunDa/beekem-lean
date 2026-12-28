import Scratch.BeeKEMPPT.Research.matrix.SquareZero

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ) {l : ℝ}

def project (l : ℝ) := if l = 0 then orth C else cols C l

def gap (l : ℝ) := C * (1 - project C l)

omit [DecidableEq J] in
theorem project_symm : (project C l)ᵀ = project C l := by
  unfold project
  split
  · exact orth_symm C
  · exact cols_symm C

omit [DecidableEq J] in
theorem project_firm (hl : 0 ≤ l) : Firm (project C l) := by
  unfold project
  split
  · exact orth_firm C
  next h => exact cols_firm C (lt_of_le_of_ne hl (Ne.symm h))

theorem project_traces (hl : 0 ≤ l) : (project Cᵀ l).trace = (project C l).trace := by
  rcases hl.eq_or_lt with h | h
  · simpa only [project, ite_eq_left h.symm] using orth_traces C
  · simp only [project, ite_eq_right h.ne', cols, transpose_transpose]
    exact traces C h

theorem project_mono (hl : 0 ≤ l) (i : I) (j : J) :
    project (remove C i) l j j ≤ project C l j j := by
  rcases hl.eq_or_lt with h | h
  · simp only [project, ite_eq_left h.symm]
    exact orth_mono C i j
  · simp only [project, ite_eq_right h.ne']
    exact leverage_mono C h i j

theorem delete_eq (hl : 0 ≤ l) (i : I) :
    C i ᵥ* (1 - project C l) =
      (1 - project Cᵀ l i i) • (C i ᵥ* (1 - project (remove C i) l)) := by
  rcases hl.eq_or_lt with h | h
  · simp only [project, ite_eq_left h.symm]
    exact orth_delete C i
  · simp only [project, ite_eq_right h.ne', cols, transpose_transpose]
    exact delete C h i

theorem gap_energy (hl : 0 ≤ l) :
    (∑ i, ∑ j, (gap C l i j)^2) =
      l * (project C l - project C l * project C l).trace := by
  rcases hl.eq_or_lt with h | h
  · subst l
    simp [gap, project, Matrix.mul_sub, orth_fix]
  · simp only [gap, project, ite_eq_right h.ne']
    exact energy C h

theorem gap_energy_le (hl : 0 ≤ l) :
    (∑ i, ∑ j, (gap C l i j)^2) ≤ l * (project C l).trace := by
  rcases hl.eq_or_lt with h | h
  · rw [gap_energy C hl, ← h, zero_mul, zero_mul]
  · simp only [gap, project, ite_eq_right h.ne']
    exact energy_le C h

variable (M : Matrix I I ℝ)

def predict (l : ℝ) (i : I) :=
  let P := project (remove M i) l
  (P - diagonal P.diag) *ᵥ M i

def T (l : ℝ) (i : I) := predict M l i i

def H (l : ℝ) (i : I) := project Mᵀ l i i

def smallDiag (l : ℝ) (i : I) := project (remove M i) l i i

theorem pred_row (l : ℝ) (i : I) :
    T M l i = (M i ᵥ* project (remove M i) l) i - smallDiag M l i * M i i := by
  unfold T predict smallDiag
  rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, diag_apply, ← mulVec_transpose, project_symm]

theorem pred_off (l : ℝ) (i : I) :
    T M l i = ∑ j ∈ univ.erase i, M i j * project (remove M i) l j i := by
  rw [pred_row, sum_erase_eq_sub (mem_univ _), mul_comm (M i i)]
  rfl

theorem pred_energy (hl : 0 ≤ l) (i : I) :
    ∑ j, (predict M l i j)^2 ≤ ∑ j, (M i j)^2 :=
  off_diagonal (project_firm (remove M i) hl) (M i)

theorem diag_gap (hl : 0 ≤ l) :
    (∑ i, (gap M l i i)^2) ≤ l * (project M l).trace :=
  (sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ (gap M l i j)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans (gap_energy_le M hl)

theorem decompose (hl : 0 ≤ l) (i : I) :
    M i i - T M l i =
      gap M l i i + (1 - H M l i) * smallDiag M l i * M i i +
      H M l i * (M i i - T M l i) := by
  rw [gap, Matrix.mul_apply_eq_vecMul, delete_eq M hl, Pi.smul_apply, smul_eq_mul,
    vecMul_sub, vecMul_one, Pi.sub_apply, pred_row, H]
  ring

end Proofs.BeeKEM.Security.SquarePrediction
