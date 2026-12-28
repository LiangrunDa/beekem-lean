import Scratch.BeeKEMPPT.Research.matrix.SquareMoment

noncomputable section
namespace Proofs.BeeKEM.Security.SquarePrediction
open Matrix Finset
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Matrix I J ℝ) (e : Equiv.Perm J)

omit [DecidableEq I] [DecidableEq J] in
theorem orth_perm : orth (C.submatrix id e) = (orth C).submatrix e e := by
  let B := C.submatrix id e
  let P := (orth C).submatrix e e
  have sym : Pᵀ = P := by
    unfold P
    rw [transpose_submatrix, orth_symm]
  have bp : B*P = B := by
    unfold B P
    rw [submatrix_mul_equiv, orth_fix]
  have left : orth B * P = orth B := by
    obtain ⟨Y,h⟩ := orth_factor B
    rw [h, Matrix.mul_assoc, bp]
  have right : P * orth B = P := by
    obtain ⟨Y,h⟩ := orth_factor C
    have eq : P = Y.submatrix e id * B := by
      unfold P B
      rw [h, submatrix_mul _ _ _ id _ Function.bijective_id]
    rw [eq, Matrix.mul_assoc, orth_fix]
  have key := congrArg Matrix.transpose left
  rw [transpose_mul, sym, orth_symm, right] at key
  exact key.symm

omit [DecidableEq J] in
theorem cols_perm (l : ℝ) : cols (C.submatrix id e) l = (cols C l).submatrix e e := by
  have g : gram (C.submatrix id e)ᵀ l = gram Cᵀ l := by
    simp only [gram, transpose_transpose, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  unfold cols rows
  rw [g, transpose_transpose, transpose_transpose, transpose_submatrix]
  rw [submatrix_mul _ _ e id e Function.bijective_id,
    submatrix_mul _ _ e id id Function.bijective_id, submatrix_id_id]

omit [DecidableEq J] in
theorem project_perm (l : ℝ) :
    project (C.submatrix id e) l = (project C l).submatrix e e := by
  unfold project
  split
  · exact orth_perm C e
  · exact cols_perm C e l

theorem predict_coord (M : Matrix I I ℝ) (l : ℝ) (i j : I) :
    predict M l i j = (∑ r, project (remove M i) l j r * M i r) -
      project (remove M i) l j j * M i j := by
  unfold predict
  rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, diag_apply]
  rfl

theorem predict_perm (M : Matrix I I ℝ) (l : ℝ) (u : Equiv.Perm I) (i j : I) :
    predict (M.submatrix id u) l i j = predict M l i (u j) := by
  have same : remove (M.submatrix id u) i = (remove M i).submatrix id u := rfl
  rw [predict_coord, predict_coord, same, project_perm]
  exact congrArg (· - project (remove M i) l (u j) (u j) * M i (u j))
    (Fintype.sum_equiv u _ _ fun _ ↦ rfl)

variable {Ω : Type*} [Fintype Ω] (X : Ω → Matrix I I ℝ) (A : Finset I)

def Exchangeable : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∃ e : Equiv.Perm Ω, ∀ w,
    X (e w) = (X w).submatrix id (Equiv.swap i j)

theorem same_square (h : Exchangeable X A) (l : ℝ) {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    (𝔼 w, (T (X w) l i)^2) = 𝔼 w, (predict (X w) l i j)^2 := by
  obtain ⟨e,hx⟩ := h i hi j hj
  symm
  refine Fintype.expect_equiv e _ _ fun w ↦ ?_
  rw [T, hx w, predict_perm, Equiv.swap_apply_left]

theorem fair_row (h : Exchangeable X A) {l : ℝ} (hl : 0 ≤ l) {i : I} (hi : i ∈ A) :
    (𝔼 w, (T (X w) l i)^2) ≤ (𝔼 w, ∑ j, (X w i j)^2) / (A.card : ℝ) := by
  rw [le_div_iff₀' (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))]
  calc
    _ = ∑ _j ∈ A, 𝔼 w, (T (X w) l i)^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ j ∈ A, 𝔼 w, (predict (X w) l i j)^2 :=
      sum_congr rfl fun _ hj ↦ same_square X A h l hi hj
    _ ≤ _ := by
      rw [← expect_sum_comm]
      exact expect_le_expect fun w _ ↦
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦ sq_nonneg _)).trans
          (pred_energy (X w) hl i)

theorem fair_energy (h : Exchangeable X A) {l : ℝ} (hl : 0 ≤ l) :
    (𝔼 w, 𝔼 i, if i ∈ A then (T (X w) l i)^2 else 0) ≤
      𝔼 w, 𝔼 i ∈ A, 𝔼 j, (X w i j)^2 := by
  have mask (f : I → ℝ) :
      (𝔼 i, if i ∈ A then f i else 0) = (∑ i ∈ A, f i) / (Fintype.card I : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
    simp
  have rewriteRows (f : Ω → I → I → ℝ) :
      (𝔼 w, 𝔼 i ∈ A, 𝔼 j, f w i j) =
      (∑ i ∈ A, (𝔼 w, ∑ j, f w i j) / (A.card : ℝ)) / (Fintype.card I : ℝ) := by
    rw [expect_comm, expect_eq_sum_div_card]
    have row (i : I) : (𝔼 w, 𝔼 j, f w i j) =
        (𝔼 w, ∑ j, f w i j) / (Fintype.card I : ℝ) := by
      rw [expect_div]
      exact expect_congr rfl fun _ _ ↦ Fintype.expect_eq_sum_div_card _
    simp_rw [row]
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  rw [rewriteRows (fun w i j ↦ (X w i j)^2)]
  simp_rw [mask]
  rw [← expect_div, expect_sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ hi ↦ fair_row X A h hl hi) (Nat.cast_nonneg _)

end Proofs.BeeKEM.Security.SquarePrediction
