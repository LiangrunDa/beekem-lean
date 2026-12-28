import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.FreshProbability

open Real

noncomputable section

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]

def signed (v : I → ℝ) (s : I → Bool) : ℝ :=
  ∑ i, if s i then v i else -v i

theorem one_sign (a v : ℝ) (hv : v ^ 2 ≤ 1) :
    (∑ b : Bool, exp (a * (if b then v else -v))) ≤ 2 * exp (a ^ 2 / 2) := by
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_neg]
  have h : (a * v)^2 / 2 ≤ a^2 / 2 := by
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
  have k := (Real.cosh_le_exp_half_sq (a * v)).trans (Real.exp_le_exp.mpr h)
  rw [Real.cosh_eq] at k
  linarith

theorem exponential (a : ℝ) (v : I → ℝ) (hv : ∀ i, v i ^ 2 ≤ 1) :
    (∑ s : I → Bool, exp (a * signed v s)) ≤
      Fintype.card (I → Bool) * exp (Fintype.card I * (a^2/2)) := by
  let f : I → Bool → ℝ := fun i b ↦ exp (a * (if b then v i else -v i))
  have h : (∏ i, ∑ b, f i b) ≤ ∏ _i : I, 2 * exp (a^2/2) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ exp_nonneg _) ?_
    exact fun i _ ↦ one_sign a (v i) (hv i)
  rw [Fintype.prod_sum f, Finset.prod_const, Finset.card_univ, mul_pow] at h
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.exp_natCast_mul]
  simp only [signed, Finset.mul_sum, Real.exp_sum]
  exact h

theorem tangent {Ω : Type} [Fintype Ω] (X : Ω → ℝ) (u : ℝ)
    (h : (∑ s, exp (X s)) ≤ Fintype.card Ω * exp u) :
    (∑ s, X s) ≤ Fintype.card Ω * u := by
  have b : (∑ s, (X s - u + 1)) * exp u ≤ ∑ s, exp (X s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp (X s - u)) (exp_nonneg u)
    rwa [← Real.exp_add, sub_add_cancel] at k
  have c := le_of_mul_le_mul_right (b.trans h) (exp_pos u)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at c
  linarith

theorem selected [Nonempty C] (a : ℝ) (v : C → I → ℝ)
    (hv : ∀ c i, v c i ^ 2 ≤ 1) (pick : (I → Bool) → C) :
    a * (∑ s : I → Bool, signed (v (pick s)) s) ≤
      Fintype.card (I → Bool) *
        (log (Fintype.card C) + Fintype.card I * (a^2/2)) := by
  rw [Finset.mul_sum]
  apply tangent
  rw [Real.exp_add, Real.exp_log (by exact_mod_cast Fintype.card_pos)]
  calc
    _ ≤ ∑ s : I → Bool, ∑ c, exp (a * signed (v c) s) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact Finset.single_le_sum (f := fun c ↦ exp (a * signed (v c) s))
        (fun _ _ ↦ exp_nonneg _) (Finset.mem_univ (pick s))
    _ ≤ ∑ _c : C, Fintype.card (I → Bool) * exp (Fintype.card I * (a^2/2)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun c _ ↦ exponential a (v c) (hv c)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem rounds [Nonempty C] {U : Type} [Fintype U] (a : ℝ) (v : C → I → ℝ)
    (hv : ∀ c i, v c i ^ 2 ≤ 1) (pick : U → (I → Bool) → C) :
    a * (∑ s : I → Bool, ∑ t, signed (v (pick t s)) s) ≤
      Fintype.card U * (Fintype.card (I → Bool) *
        (log (Fintype.card C) + Fintype.card I * (a^2/2))) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ selected a v hv (pick t))
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem residual [Nonempty C] {U : Type} [Fintype U] (a : ℝ) (ha : 0 ≤ a)
    (v : C → I → ℝ) (hv : ∀ c i, v c i ^ 2 ≤ 1)
    (pick : U → (I → Bool) → C) (J R : (I → Bool) → ℝ)
    (fit : ∀ s, J s ≤ (∑ t, signed (v (pick t s)) s) + R s) :
    a * (∑ s : I → Bool, J s) ≤
      Fintype.card U * (Fintype.card (I → Bool) *
        (log (Fintype.card C) + Fintype.card I * (a^2/2))) +
        a * (∑ s : I → Bool, R s) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ fit s)
  rw [Finset.sum_add_distrib] at h
  refine (mul_le_mul_of_nonneg_left h ha).trans ?_
  rw [mul_add]
  exact add_le_add_left (rounds a v hv pick) _

end

end BeeKEM.Research.FreshProbability

#print axioms BeeKEM.Research.FreshProbability.selected

#print axioms BeeKEM.Research.FreshProbability.residual
