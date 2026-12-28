import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.AffineFeature
open Finset

variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

abbrev Index (I P : Type*) := I × (P → I)

theorem dimension [DecidableEq P] : Fintype.card (Index I P) = Fintype.card I ^ (Fintype.card P + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, pow_succ']

def eval (a u : I → ℝ) : ℝ := ∑ j, a j * u j

def polynomial (t : P → ℝ) (x : ℝ) : ℝ := ∏ p, (t p - x)

def feature (u : I → ℝ) (q : Index I P) : ℝ := u q.1 * ∏ p, u (q.2 p)

def constant [DecidableEq I] (i₀ : I) (a : ℝ) (j : I) : ℝ :=
  if i₀ = j then a else 0

theorem constant_eval [DecidableEq I] (i₀ : I) (a : ℝ) (u : I → ℝ) (hu : u i₀ = 1) :
    eval (constant i₀ a) u = a := by
  simp [constant, eval, ite_mul, hu]

def factor (l a : I → ℝ) (j : I) : ℝ := a j - l j

def coefficient (l : I → ℝ) (t : P → I → ℝ) (δ : I → ℝ) (q : Index I P) : ℝ :=
  δ q.1 * ∏ p, factor l (t p) (q.2 p)

omit [Fintype I] in

theorem same_support (l : I → ℝ) (t : P → I → ℝ) (χ : J → ℝ) (d : J → I → ℝ)
    (q : Index I P) :
    coefficient l t (fun j ↦ ∑ a, χ a * d a j) q =
      ∑ a, χ a * coefficient l t (d a) q := by
  simp only [coefficient, sum_mul, mul_assoc]

theorem factor_eval (l u a : I → ℝ) :
    eval (factor l a) u = eval a u - eval l u := by
  simp only [eval, factor, sub_mul, sum_sub_distrib]

variable [DecidableEq P]

theorem feature_eval (l : I → ℝ) (t : P → I → ℝ) (δ u : I → ℝ) :
    eval (coefficient l t δ) (feature u) =
      polynomial (fun p ↦ eval (t p) u) (eval l u) * eval δ u := by
  have mul (j : I) (z : P → I) :
      coefficient l t δ (j,z) * feature u (j,z) =
        (δ j * u j) * ∏ p, (factor l (t p) (z p) * u (z p)) := by
    rw [prod_mul_distrib, coefficient, feature]
    dsimp only
    ring
  rw [eval, Fintype.sum_prod_type]
  simp_rw [mul, ← mul_sum, ← Fintype.prod_sum (fun p j ↦ factor l (t p) j * u j),
    ← sum_mul]
  have hf (p : P) : (∑ j, factor l (t p) j * u j)  = eval (t p) u - eval l u :=
    factor_eval l u (t p)
  simp_rw [hf]
  exact mul_comm _ _

theorem weighted {N : Type*} [Fintype N] (l δ : N → I → ℝ) (t : N → P → I → ℝ) (w : N → ℝ)
    (balanced : ∀ q, ∑ i, w i * coefficient (l i) (t i) (δ i) q = 0)
    (u : I → ℝ) :
    ∑ i, w i * (polynomial (fun p ↦ eval (t i p) u) (eval (l i) u) * eval (δ i) u) = 0 := by
  simp_rw [← feature_eval _ _ _ u]
  unfold eval
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, balanced, zero_mul, sum_const_zero]

end Proofs.BeeKEM.Security.AffineFeature
