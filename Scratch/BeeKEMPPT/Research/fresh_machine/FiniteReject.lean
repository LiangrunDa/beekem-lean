module

public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.FiniteReject

open Finset IdealSecret
open scoped BigOperators

variable {n : ℕ}

def sign (x : Bool) : ℝ := if x then 1 else -1

theorem first (a b : ℝ) :
    (𝔼 x, (sign x * a + b)^2) = a^2 + b^2 := by
  have e := Fintype.card_mul_expect (fun x => (sign x * a + b)^2)
  rw [Fintype.sum_bool, Fintype.card_bool] at e
  norm_num [sign] at e ⊢
  nlinarith

theorem fair_square (c : Fin n → ℝ) :
    (𝔼 s : Bits n, (∑ i, sign (s i) * c i)^2) = ∑ i, c i^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun s : Bits (n+1) => (∑ i, sign (s i) * c i)^2
    let j : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
    refine (Fintype.expect_equiv j (f ∘ j) f (fun _ => rfl)).symm.trans ?_
    rw [uniform_product, expect_comm, Fin.sum_univ_succ]
    have eq (i : Bool) (t : Bits n) :
        (f ∘ j) (i,t) = (sign i * c 0 + ∑ k, sign (t k) * c k.succ)^2 := by
      simp only [f, j, Function.comp_apply, Fin.consEquiv_apply, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    simp_rw [eq, first, expect_add_distrib, Fintype.expect_const, ih (fun k => c k.succ)]

theorem fair_abs (c : Fin n → ℝ) :
    (𝔼 s : Bits n, |∑ i, sign (s i) * c i|) ≤ Real.sqrt (∑ i, c i^2) := by
  apply Real.le_sqrt_of_sq_le
  have e := expect_mul_sq_le_sq_mul_sq univ (fun _ : Bits n => (1 : ℝ))
    (fun s => |∑ i, sign (s i) * c i|)
  simp only [one_mul, one_pow, Fintype.expect_const, sq_abs, fair_square c] at e
  exact e

variable {J : Type}

def bound (D : Finset J) (c : Fin n → J → ℝ) (s : Bits n) :=
  ∑ j ∈ D, |∑ i, sign (s i) * c i j|

def cost (D : Finset J) (c : Fin n → J → ℝ) :=
  ∑ j ∈ D, Real.sqrt (∑ i, c i j ^ 2)

theorem fair (D : Finset J) (c : Fin n → J → ℝ) :
    (𝔼 s, bound D c s) ≤ cost D c := by
  unfold bound cost
  rw [expect_sum_comm]
  exact sum_le_sum fun j _ => fair_abs (fun i => c i j)

theorem cost_le (D : Finset J) (c : Fin n → J → ℝ) (w : J → ℝ)
    (h : ∀ j ∈ D, ∀ i, |c i j| ≤ w j) :
    cost D c ≤ Real.sqrt n * ∑ j ∈ D, w j := by
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases hn : n = 0
  · subst n
    simp
  have hw := (abs_nonneg _).trans (h j hj ⟨0,Nat.pos_of_ne_zero hn⟩)
  rw [← Real.sqrt_sq hw, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  have a := sum_le_sum (s := univ) fun i _ => sq_le_sq.mpr
    ((h j hj i).trans (le_abs_self (w j)))
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using a

def accept (D : Finset J) (c : Fin n → J → ℝ) (t : ℝ) (s : Bits n) : ℝ :=
  if t ≤ bound D c s then 1 else 0

theorem fair_accept (D : Finset J) (c : Fin n → J → ℝ) (t : ℝ) :
    t * (𝔼 s, accept D c t s) ≤ cost D c := by
  rw [mul_expect]
  refine le_trans ?_ (fair D c)
  apply expect_le_expect
  intro s _
  unfold accept
  split
  · simpa only [mul_one]
  · rw [mul_zero]
    exact sum_nonneg fun j _ => abs_nonneg _

theorem true_score (D : Finset J) (c : Fin n → J → ℝ) (s : Bits n)
    (a : J → ℝ) (f e : Fin n → ℝ)
    (ha : ∀ j ∈ D, |a j| ≤ 1)
    (he : ∀ i, f i = (∑ j ∈ D, c i j * a j) + e i) :
    (∑ i, sign (s i) * f i) ≤ bound D c s + ∑ i, sign (s i) * e i := by
  simp_rw [he, mul_add, mul_sum, ← mul_assoc, sum_add_distrib]
  apply add_le_add_left
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ha j hj)

theorem true_accept (D : Finset J) (c : Fin n → J → ℝ) (t : ℝ) (s : Bits n)
    (a : J → ℝ) (f e : Fin n → ℝ)
    (ha : ∀ j ∈ D, |a j| ≤ 1)
    (he : ∀ i, f i = (∑ j ∈ D, c i j * a j) + e i)
    (hf : 2*t ≤ ∑ i, sign (s i) * f i)
    (ht : (∑ i, sign (s i) * e i) ≤ t) : accept D c t s = 1 := by
  unfold accept
  exact ite_eq_left (by linarith [true_score D c s a f e ha he])

end Proofs.BeeKEM.Security.ScalarTransfer.Record.FiniteReject
end
