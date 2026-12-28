import Scratch.BeeKEMPPT.Research.matrix.FacetGrid
import Mathlib.Tactic.FieldSimp

namespace Proofs.BeeKEM.Security.Facet
open Finset

def size (I : Type*) [Fintype I] (B : ℚ) : ℚ := Fintype.card I * B

def growth (I : Type*) [Fintype I] (B : ℚ) : ℚ := 1 + size I B * bound I B

def tol (I : Type*) [Fintype I] (B : ℚ) (n : ℕ) : ℚ :=
  1 / (4 * bound I B * growth I B ^ (n+1))

def margin (I : Type*) [Fintype I] (B : ℚ) : ℚ := tol I B (Fintype.card I)

variable {I : Type*} [Fintype I] {B : ℚ}

theorem size_nonneg (I : Type*) [Fintype I] (hB : 1 ≤ B) : 0 ≤ size I B :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB)

theorem growth_one (I : Type*) [Fintype I] (hB : 1 ≤ B) : 1 ≤ growth I B :=
  le_add_of_nonneg_right (mul_nonneg (size_nonneg I hB) (bound_pos I hB).le)

theorem tol_pos (I : Type*) [Fintype I] (hB : 1 ≤ B) (n : ℕ) : 0 < tol I B n :=
  one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (bound_pos I hB))
    (pow_pos (zero_lt_one.trans_le (growth_one I hB)) _))

theorem tol_anti (I : Type*) [Fintype I] (hB : 1 ≤ B) {m n : ℕ} (h : m ≤ n) :
    tol I B n ≤ tol I B m := by
  have hm : 0 < 4 * bound I B := mul_pos (by norm_num) (bound_pos I hB)
  exact one_div_le_one_div_of_le
    (mul_pos hm (pow_pos (zero_lt_one.trans_le (growth_one I hB)) _))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (growth_one I hB) (Nat.succ_le_succ h)) hm.le)

theorem tol_step (I : Type*) [Fintype I] (hB : 1 ≤ B) (n : ℕ) :
    growth I B * tol I B (n+1) = tol I B n := by
  have hl := zero_lt_one.trans_le (growth_one I hB)
  have hd := bound_pos I hB
  rw [tol, tol, pow_succ _ (n+1)]
  field_simp

theorem tol_grid (I : Type*) [Fintype I] (hB : 1 ≤ B) (n : ℕ) :
    bound I B * (growth I B * tol I B n) < 1 := by
  have hl := zero_lt_one.trans_le (growth_one I hB)
  have hd := bound_pos I hB
  have h : bound I B * (growth I B * tol I B 0) = 1/4 := by
    rw [tol, zero_add, pow_one]
    field_simp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tol_anti I hB (Nat.zero_le n)) hl.le) hd.le) ?_
  rw [h]
  norm_num

theorem variation {a : I → ℤ} (ha : ∀ i, |(a i : ℚ)| ≤ B)
    {x y : I → ℚ} {r : ℚ} (hxy : ∀ i, |x i - y i| ≤ r) :
    |eval a x - eval a y| ≤ size I B * r := by
  rw [eval, eval, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : I) : |(a i : ℚ)*x i - (a i : ℚ)*y i| ≤ B * r := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (ha i) (hxy i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  refine (sum_le_sum fun i _ ↦ h i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, size, mul_assoc]

theorem close (hB : 1 ≤ B) {n : ℕ} (hn : n ≤ Fintype.card I)
    {a : I → ℤ} (ha : ∀ i, |(a i : ℚ)| ≤ B) {b : ℤ} {x u : I → ℚ}
    (hx : ∀ i, |x i - u i| ≤ bound I B * tol I B n)
    (pos : 0 < eval a x - b) (near : eval a u - b ≤ margin I B) :
    bound I B * (eval a x - b) < 1 ∧ |eval a u - b| ≤ growth I B * tol I B n := by
  have hv := (abs_le.mp (variation ha hx)).2
  have hu := near.trans (tol_anti I hB hn)
  have ht := tol_pos I hB n
  have hd : eval a x - b ≤ growth I B * tol I B n := by
    rw [growth, add_mul, one_mul, mul_assoc]
    linarith
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (bound_pos I hB).le)
    (tol_grid I hB n), abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [growth, add_mul, one_mul, mul_assoc]
    linarith
  · exact hu.trans (le_mul_of_one_le_left ht.le (growth_one I hB))

end Proofs.BeeKEM.Security.Facet
