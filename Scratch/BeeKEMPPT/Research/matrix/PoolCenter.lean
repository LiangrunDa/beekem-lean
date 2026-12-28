import Scratch.BeeKEMPPT.Research.matrix.PoolMoment

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem H_sum (u : J) : ∑ v, H u v = 0 := by
  have hp : (Fintype.card J : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)).ne'
  simp [H,sum_sub_distrib,hp]

theorem H_symm (u v : J) : H u v = H v u := by simp [H,eq_comm]

theorem H_idem (u r : J) : ∑ v, H u v * H v r = H u r := by
  have eq (v : J) : H u v * H v r = (if v = r then H u v else 0) -
      H u v * (1 / Fintype.card J) := by
    simp only [H,mul_sub,mul_ite,mul_one,mul_zero]
  simp only [eq, sum_sub_distrib, ← sum_mul, H_sum, zero_mul, sub_zero]
  simp

omit [Fintype I] in
theorem symmetric (a b : Cell I J) : C I J a b = C I J b a := by
  simp only [C,of_apply]
  rw [H_symm a.2.1 b.2.1, H_symm a.2.2 b.2.2]
  simp only [eq_comm (a := a.1)]

omit [Fintype I] in
theorem transpose (I J : Type*) [DecidableEq I] [DecidableEq J] [Fintype J] :
    (C I J)ᵀ = C I J := by
  ext a b
  exact symmetric b a

theorem action (x : Cell I J → ℝ) (i : I) (u v : J) :
    (C I J *ᵥ x) (i,u,v) = ∑ r, ∑ t, H u r * H v t * x (i,r,t) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [C, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]

theorem idem (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    C I J * C I J = C I J := by
  ext ⟨i,u,v⟩ ⟨j,r,t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [C, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  by_cases hi : i = j
  · subst j
    simp only [↓reduceIte]
    have ht (a b : J) :
        H u a * H v b * (H a r * H b t) = H u a * H a r * (H v b * H b t) := by ring
    simp_rw [ht, ← mul_sum, H_idem, ← sum_mul, H_idem]
  · simp [hi]

omit [Fintype I] in
theorem zero_block (a : Cell I J) (j : I) :
    ∑ k : J × J, C I J a (j,k) = 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : a.1 = j <;> simp [C,h,← mul_sum,H_sum]

theorem trace (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hm : 2 ≤ Fintype.card J) :
    (C I J).trace = (Fintype.card I : ℝ) * ((Fintype.card J : ℝ)-1)^2 := by
  have hp : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr (by omega)
  simp only [Matrix.trace,diag_apply,C,of_apply,↓reduceIte,H,sum_const,card_univ,nsmul_eq_mul,
    Cell,Fintype.card_prod,Nat.cast_mul]
  field_simp

end Proofs.BeeKEM.Security.Pool
