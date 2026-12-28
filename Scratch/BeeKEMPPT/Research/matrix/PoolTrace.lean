import Scratch.BeeKEMPPT.Research.matrix.PoolCenter
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

abbrev Operator (I J : Type*) := Matrix (Cell I J) (Cell I J) ℝ

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : Operator I J}

def Supported (P : Operator I J) := C I J * P * C I J = P

theorem Supported.right (h : Supported P) : P * C I J = P := by
  calc
    _ = (C I J * P * C I J) * C I J := by rw [show C I J * P * C I J = P from h]
    _ = _ := by rw [Matrix.mul_assoc,idem]; exact h

theorem Supported.left (h : Supported P) : C I J * P = P := by
  calc
    _ = C I J * (C I J * P * C I J) := by rw [show C I J * P * C I J = P from h]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, idem]; exact h

theorem row_block (h : P * C I J = P) (a : Cell I J) (j : I) :
    ∑ k : J × J, P a (j,k) = 0 := by
  conv_lhs => rw [← h]
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum, zero_block, mul_zero, sum_const_zero]

theorem col_block (h : C I J * P = P) (a : Cell I J) (j : I) :
    ∑ k : J × J, P (j,k) a = 0 := by
  have hr : Pᵀ * C I J = Pᵀ := by
    rw [← transpose I J, ← transpose_mul, h]
  exact row_block hr a j

theorem trace_row (hm : 2 ≤ Fintype.card J) (h : P * C I J = P) (a : Cell I J) :
    ∑ b, P a b * pair a b = P a a / ((Fintype.card J : ℝ)-1) := by
  have hsum : ∑ b, P a b = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [row_block h,sum_const_zero]
  have hm' : ∑ b, P a b * C I J a b = P a a := by
    simp_rw [symmetric a]
    exact congrArg (fun M ↦ M a a) h
  simp only [second hm, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div,
    ← sum_mul, hsum, hm', zero_mul, zero_div, zero_add]

omit [DecidableEq I] [DecidableEq J] in
theorem expand (P : Operator I J) (f : Cell I J → ℝ) :
    f ⬝ᵥ (P *ᵥ f) = ∑ a, ∑ b, P a b * (f a * f b) := by
  simp only [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem expected (hm : 2 ≤ Fintype.card J) (h : P * C I J = P) :
    (𝔼 π : Draw I J, B π ⬝ᵥ (P *ᵥ B π)) = P.trace / ((Fintype.card J : ℝ)-1) := by
  simp only [expand,expect_sum_comm,← mul_expect]
  change ∑ a, ∑ b, P a b * pair a b = _
  simp only [trace_row hm h, ← sum_div, Matrix.trace, diag_apply]

theorem projected (hm : 2 ≤ Fintype.card J) (h : C I J * P * C I J = P) :
    (𝔼 π : Draw I J, B π ⬝ᵥ (P *ᵥ B π)) = P.trace / ((Fintype.card J : ℝ)-1) :=
  expected hm (Supported.right h)

end Proofs.BeeKEM.Security.Pool
