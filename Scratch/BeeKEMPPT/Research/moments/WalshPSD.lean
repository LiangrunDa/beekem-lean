import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! Exact equivalence of the public group PSD and the probability table. -/

namespace WalshPSD

noncomputable section

open Finset
open scoped Matrix

abbrev Word (ι : Type*) := ι → ZMod 2

def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    simp [bitSign, ZModModule.add_self]

variable {ι : Type*} [Fintype ι]

/-- The Walsh character at a finite bit vector. -/
def χ (z c : Word ι) : ℝ := ∏ i, bitSign (z i * c i)

theorem χ_add (z c d : Word ι) : χ z (c + d) = χ z c * χ z d := by
  simp [χ, mul_add, bitSign_add, prod_mul_distrib]

theorem χ_add_left (z w c : Word ι) : χ (z + w) c = χ z c * χ w c := by
  simp [χ, add_mul, bitSign_add, prod_mul_distrib]

@[simp] theorem χ_zero (z : Word ι) : χ z 0 = 1 := by simp [χ, bitSign]

variable [DecidableEq ι]

private theorem χ_shift (c : Word ι) (hc : c ≠ 0) : ∃ z, χ z c = -1 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  refine ⟨Pi.single i 1, ?_⟩
  rw [χ, prod_eq_single_of_mem i (mem_univ _)]
  · simp [bitSign, hi]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, bitSign]

theorem orthogonality (c d : Word ι) :
    ∑ z, χ z c * χ z d = if c = d then (Fintype.card (Word ι) : ℝ) else 0 := by
  simp_rw [← χ_add]
  split
  next h => subst d; simp [ZModModule.add_self]
  next h =>
    have hc : c + d ≠ 0 := by rw [← ZModModule.sub_eq_add]; exact sub_ne_zero.mpr h
    obtain ⟨w, hw⟩ := χ_shift _ hc
    have hs : ∑ z, χ z (c + d) = ∑ z, χ (w + z) (c + d) :=
      (Fintype.sum_equiv (Equiv.addLeft w) _ _ fun _ ↦ rfl).symm
    simp_rw [χ_add_left, hw, neg_one_mul, sum_neg_distrib] at hs
    linarith

/-- The probability candidate obtained by the inverse Walsh transform. -/
def weight (y : Word ι → ℝ) (z : Word ι) : ℝ :=
  (∑ c, χ z c * y c) / Fintype.card (Word ι)

theorem weight_nonneg (y : Word ι → ℝ)
    (h : (Matrix.of fun c d ↦ y (c + d)).PosSemidef) (z : Word ι) :
    0 ≤ weight y z := by
  have hn := h.dotProduct_mulVec_nonneg (χ z)
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply] at hn
  have he (c : Word ι) : χ z c * (∑ d, y (c + d) * χ z d) = ∑ d, χ z d * y d := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft c)
    intro d
    change χ z c * (y (c + d) * χ z d) = χ z (c + d) * y (c + d)
    rw [χ_add]
    ring
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hn
  have hcard : 0 < (Fintype.card (Word ι) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact div_nonneg (nonneg_of_mul_nonneg_right hn hcard) hcard.le

theorem inversion (y : Word ι → ℝ) (c : Word ι) : ∑ z, weight y z * χ z c = y c := by
  have hcard : 0 < (Fintype.card (Word ι) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div]
  apply (div_eq_iff hcard.ne').mpr
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ d, y d * (∑ z, χ z d * χ z c) := by
      apply sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by simp [orthogonality]

/-- A normalized character moment matrix is PSD exactly for moments of probability laws. -/
theorem psd_iff_probability (y : Word ι → ℝ) :
    (y 0 = 1 ∧ (Matrix.of fun c d ↦ y (c + d)).PosSemidef) ↔
      ∃ p : Word ι → ℝ, (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
        ∀ c, ∑ z, p z * χ z c = y c := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨weight y, weight_nonneg y h, by simpa [h0] using inversion y 0, inversion y⟩
  · rintro ⟨p, hp, h1, hy⟩
    refine ⟨by simpa [h1] using (hy 0).symm, ?_⟩
    have he : Matrix.of (fun c d ↦ y (c + d)) =
        ∑ z, p z • Matrix.vecMulVec (χ z) (star (χ z)) := by
      ext c d
      rw [Matrix.of_apply, ← hy]
      simp [χ_add, Matrix.sum_apply, Matrix.vecMulVec]
    rw [he]
    exact Matrix.posSemidef_sum _ fun z _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (χ z)).smul (hp z)

end

end WalshPSD
