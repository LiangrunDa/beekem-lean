import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.Facet
open Matrix Finset
open scoped Matrix

def bound (I : Type*) [Fintype I] (B : ℚ) : ℚ :=
  (Nat.factorial (Fintype.card I) : ℚ) * B ^ Fintype.card I

variable {I : Type*} [Fintype I] {B ε : ℚ}

def eval (a : I → ℤ) (x : I → ℚ) := ∑ i, (a i : ℚ) * x i

def rational (M : Matrix I I ℤ) : Matrix I I ℚ := M.map (fun a ↦ (a : ℚ))

def Bounded (M : Matrix I I ℤ) (B : ℚ) : Prop := ∀ i j, |(M i j : ℚ)| ≤ B

theorem bound_pos (I : Type*) [Fintype I] (hB : 1 ≤ B) : 0 < bound I B :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (zero_lt_one.trans_le hB) _)

private theorem integral {m : ℤ} (hm : m ≠ 0) : 1 ≤ |(m : ℚ)| := by
  have h : 0 < |m| := abs_pos.mpr hm
  exact_mod_cast (show 1 ≤ |m| by omega)

variable [DecidableEq I]

theorem det_bound {A : Matrix I I ℚ} (h : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ bound I B := by
  have hk := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := B) h
  rw [nsmul_eq_mul] at hk
  exact hk

theorem det_rat {M : Matrix I I ℤ} (h : Bounded M B) : |(M.det : ℚ)| ≤ bound I B := by
  rw [Int.cast_det]
  exact det_bound h

def solve (M : Matrix I I ℤ) (r : I → ℚ) : I → ℚ :=
  (M.det : ℚ)⁻¹ • (rational M).cramer r

theorem solve_eq {M : Matrix I I ℤ} (hm : M.det ≠ 0) (r : I → ℚ) (i : I) :
    eval (M i) (solve M r) = r i := by
  have hn : (M.det : ℚ) ≠ 0 := by exact_mod_cast hm
  change ((rational M) *ᵥ solve M r) i = r i
  rw [solve, mulVec_smul, mulVec_cramer, rational, ← Int.cast_det, inv_smul_smul₀ hn]

theorem solve_bound {M : Matrix I I ℤ} (hm : M.det ≠ 0) (h : Bounded M B)
    (hB : 1 ≤ B) {r : I → ℚ} (he : 0 < ε) (hr : ∀ i, |r i| ≤ ε) (i : I) :
    |solve M r i| ≤ bound I B * ε := by
  let y : I → ℚ := fun j ↦ r j / ε
  have hy : r = ε • y := by
    funext j
    exact (mul_div_cancel₀ (r j) he.ne').symm
  have hb : |(rational M).cramer y i| ≤ bound I B := by
    rw [cramer_apply]
    refine det_bound fun j k ↦ ?_
    by_cases hk : k = i
    · subst k
      rw [updateCol_self]
      exact (show |y j| ≤ 1 from by
        rw [show y j = r j / ε from rfl, abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
        exact hr j).trans hB
    · rw [updateCol_ne hk]
      exact h j k
  rw [solve, hy, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_inv, abs_mul, abs_of_pos he]
  have hl := inv_le_one_of_one_le₀ (integral hm)
  calc
    _ ≤ ε * |(rational M).cramer y i| :=
      mul_le_of_le_one_left (mul_nonneg he.le (abs_nonneg _)) hl
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb he.le

omit [DecidableEq I] in
private theorem dual_eval (M : Matrix I I ℤ) (c : I → ℤ) (x : I → ℚ) :
    eval (c ᵥ* M) x = ∑ i, (c i : ℚ) * eval (M i) x := by
  simp only [eval, vecMul, dotProduct, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem grid {M : Matrix I I ℤ} {x : I → ℚ} {b : I → ℤ} {S : Finset I}
    (agree : ∀ i ∉ S, eval (M i) x = b i) (a : I → ℤ) (c : ℤ)
    (stuck : ∀ i ∈ S, (M.updateRow i a).det = 0) :
    ∃ q : ℤ, (M.det : ℚ) * (eval a x - c) = q := by
  let w := Mᵀ.cramer a
  have hw : w ᵥ* M = M.det • a := by
    rw [← mulVec_transpose, show w = Mᵀ.cramer a from rfl, mulVec_cramer, det_transpose]
  have hz (i : I) (hi : i ∈ S) : w i = 0 := by
    rw [show w = Mᵀ.cramer a from rfl, cramer_transpose_apply, stuck i hi]
  have hm : (M.det : ℚ) * eval a x = eval (w ᵥ* M) x := by
    rw [hw]
    simp only [eval, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_sum, mul_assoc]
  refine ⟨(∑ i, w i * b i) - M.det * c, ?_⟩
  rw [mul_sub, hm, dual_eval, Int.cast_sub, Int.cast_mul, Int.cast_sum]
  refine congrArg (· - (M.det : ℚ) * c) (sum_congr rfl fun i _ ↦ ?_)
  by_cases hi : i ∈ S
  · simp [hz i hi]
  · rw [agree i hi, Int.cast_mul]

theorem pivot {M : Matrix I I ℤ} {x : I → ℚ} {b : I → ℤ} {S : Finset I}
    (hm : M.det ≠ 0) (h : Bounded M B) (agree : ∀ i ∉ S, eval (M i) x = b i)
    {a : I → ℤ} {c : ℤ} (pos : 0 < eval a x - c) (small : bound I B * (eval a x - c) < 1) :
    ∃ i ∈ S, (M.updateRow i a).det ≠ 0 := by
  by_contra! stuck
  obtain ⟨q, hq⟩ := grid agree a c stuck
  have hn : q ≠ 0 := by
    have hn : (M.det : ℚ) ≠ 0 := by exact_mod_cast hm
    intro hz
    rw [hz, Int.cast_zero] at hq
    exact mul_ne_zero hn pos.ne' hq
  have half := integral hn
  rw [← hq, abs_mul, abs_of_pos pos] at half
  exact small.not_ge (half.trans (mul_le_mul_of_nonneg_right (det_rat h) pos.le))

end Proofs.BeeKEM.Security.Facet
