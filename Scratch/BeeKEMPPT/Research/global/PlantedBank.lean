import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.PlantedBank

open Finset

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]

def code (u v : I → J × K) : (I → Option K) × (I → J) :=
  (fun i => if v i = u i then none else some (v i).2, fun i => (v i).1)

omit [DecidableEq I] in
theorem code_injective (u : I → J × K) : Function.Injective (code u) := by
  intro v w e
  funext i
  obtain ⟨h, l⟩ := Prod.mk.inj e
  have hx := congrFun h i
  have hy := congrFun l i
  split at hx <;> split at hx
  · exact ‹v i = u i›.trans ‹w i = u i›.symm
  · contradiction
  · contradiction
  · exact Prod.ext hy (Option.some.inj hx)

variable [Fintype I] [Fintype K] [Fintype J]

theorem count_bound (u : I → J × K)
    (p : (I → Option K) → (I → J) → ℝ)
    (nonneg : ∀ r a, 0 ≤ p r a) (mass : ∀ r, ∑ a, p r a ≤ 1) :
    (∑ v, p (code u v).1 (code u v).2) ≤
      ((Fintype.card K : ℝ) + 1) ^ Fintype.card I := by
  let g : (I → Option K) × (I → J) → ℝ := fun c => p c.1 c.2
  calc
    _ = ∑ c ∈ univ.image (code u), g c :=
      (Finset.sum_image (code_injective u).injOn).symm
    _ ≤ ∑ c, g c := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun c _ _ => nonneg _ _)
    _ = ∑ r, ∑ a, p r a := Fintype.sum_prod_type g
    _ ≤ ∑ _r : I → Option K, (1 : ℝ) := Finset.sum_le_sum (fun r _ => mass r)
    _ = _ := by simp

theorem density {Ω : Type} [Fintype Ω] (w Z : Ω → ℝ) (h : ∀ t, 0 ≤ w t)
    (total : ∑ t, w t = 1) (positive : ∀ t, 0 < Z t) {B : ℝ}
    (mean : ∑ t, w t * Z t ≤ B) :
    1 ≤ B * ∑ t, w t / Z t := by
  have h₁ : ∀ t : Ω, 0 ≤ w t * Z t :=
    fun t => mul_nonneg (h t) (positive t).le
  have h₂ : ∀ t : Ω, 0 ≤ w t / Z t :=
    fun t => div_nonneg (h t) (positive t).le
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun t _ => h₁ t) (fun t _ => h₂ t)
    (show ∀ t ∈ univ, w t ^ 2 ≤ w t * Z t * (w t / Z t) from by
      intro t _
      rw [mul_assoc, mul_div_cancel₀ _ (positive t).ne', sq])
  rw [total, one_pow] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right mean (sum_nonneg (fun t _ => h₂ t)))

end Proofs.BeeKEM.Security.PlantedBank
