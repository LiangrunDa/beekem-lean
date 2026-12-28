import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

noncomputable section
namespace Proofs.BeeKEM.Security.ColumnBound

open Finset
open scoped BigOperators RealInnerProductSpace

variable {I Ω H : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem energy (s : Ω → I → ℝ) (G : I → H)
    (h : ∀ i j, (𝔼 w, s w i * s w j) = if i = j then (1 : ℝ) else 0) :
    (𝔼 w, ‖∑ i, s w i • G i‖ ^ 2) = ∑ i, ‖G i‖ ^ 2 := by
  classical
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, expect_sum_comm, ← expect_mul, h,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem signedBound (s : Ω → I → ℝ) (G : I → H)
    (h : ∀ i j, (𝔼 w, s w i * s w j) = if i = j then (1 : ℝ) else 0)
    (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (x : Ω → H) (hx : ∀ w, x w ∈ P) :
    (𝔼 w, |∑ i, s w i * ⟪x w, G i⟫|) ^ 2 ≤
      (𝔼 w, ‖x w‖ ^ 2) * ∑ i, ‖P.starProjection (G i)‖ ^ 2 := by
  let g := fun i ↦ P.starProjection (G i)
  have row (w : Ω) : |∑ i, s w i * ⟪x w, G i⟫| ≤ ‖x w‖ * ‖∑ i, s w i • g i‖ := by
    have eq (i : I) : ⟪x w, g i⟫ = ⟪x w, G i⟫ := by
      rw [show g i = P.starProjection (G i) from rfl,
        ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hx w)]
    simpa only [inner_sum, real_inner_smul_right, eq] using
      abs_real_inner_le_norm (x w) (∑ i, s w i • g i)
  have cmp := expect_le_expect (s := univ) fun w _ ↦ row w
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun w ↦ ‖x w‖)
    (fun w ↦ ‖∑ i, s w i • g i‖)
  rw [energy s g h] at cs
  exact le_trans (pow_le_pow_left₀ (expect_nonneg fun w _ ↦ abs_nonneg _) cmp 2) cs

def sign (w : I → Bool) (i : I) : ℝ := if w i then 1 else -1

private def negateAt (i : I) (w : I → Bool) (j : I) :=
  if j = i then !(w j) else w j

private def switch (i : I) : (I → Bool) ≃ (I → Bool) :=
  Function.Involutive.toPerm (negateAt i) (by
    intro w
    funext j
    by_cases hj : j = i <;> simp [negateAt, hj])

theorem orthogonal (i j : I) :
    (𝔼 w : I → Bool, sign w i * sign w j) = if i = j then (1 : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have point (w : I → Bool) : sign w i * sign w i = 1 := by
      cases hi : w i <;> simp [sign, hi]
    simp [point]
  · rw [ite_eq_right h]
    let f := fun w : I → Bool ↦ sign w i * sign w j
    have eq : (𝔼 w, f w) = 𝔼 w, -f w := by
      apply Fintype.expect_equiv (switch i)
      intro w
      change f w = -f (negateAt i w)
      cases hi : w i <;> cases hj : w j <;> simp [f, sign, negateAt, Ne.symm h, hi, hj]
    rw [expect_neg_distrib] at eq
    change (𝔼 w, f w) = 0
    linarith

theorem fairBound (G : I → H) (P : Submodule ℝ H) [P.HasOrthogonalProjection]
    (x : (I → Bool) → H) (hx : ∀ w, x w ∈ P) (M : ℝ) (hM : ∀ w, ‖x w‖ ^ 2 ≤ M) :
    (𝔼 w, |∑ i, sign w i * ⟪x w, G i⟫|) ^ 2 ≤
      M * ∑ i, ‖P.starProjection (G i)‖ ^ 2 := by
  have cmp := expect_le_expect (s := univ) fun w _ ↦ hM w
  rw [Fintype.expect_const] at cmp
  exact (signedBound sign G orthogonal P x hx).trans
    (mul_le_mul_of_nonneg_right cmp (sum_nonneg fun _ _ ↦ sq_nonneg _))

#print axioms fairBound

end Proofs.BeeKEM.Security.ColumnBound
