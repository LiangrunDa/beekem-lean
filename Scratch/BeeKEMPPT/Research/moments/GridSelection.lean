import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bounds for choosing a uniformly random compatible table. -/

namespace GridSelection

open Finset

abbrev Pick (n : ℕ) (M : Fin n → ℕ) := (i : Fin n) → Fin (M i)
abbrev Grid (n : ℕ) (M : Fin n → ℕ) := (i : Fin n) → Fin (M i) → Bool

variable {n : ℕ} {M : Fin n → ℕ}

noncomputable def fair (s : Grid n M) : ℝ :=
  ∏ i, ∏ j, (fun _ : Bool ↦ (1:ℝ)/2) (s i j)

noncomputable def cell {m : ℕ} (a j : Fin m) (t s : Bool) : ℝ :=
  if a = j then (if s = t then 1 else 0) else 1

noncomputable def hit (t : Pick n M → Fin n → Bool) (b : Pick n M) (s : Grid n M) : ℝ :=
  ∏ i, ∏ j, cell (b i) j (t b i) (s i j)

theorem fair_nn (s : Grid n M) : 0 ≤ fair s :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by norm_num

theorem hit_nn (t : Pick n M → Fin n → Bool) (b : Pick n M) (s : Grid n M) :
    0 ≤ hit t b s :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by unfold cell; split_ifs <;> simp

theorem factor (f : (i : Fin n) → Fin (M i) → Bool → ℝ) :
    (∑ s : Grid n M, fair s * ∏ i, ∏ j, f i j (s i j)) =
    ∏ i, ∏ j, ∑ v, (1:ℝ)/2 * f i j v := by
  simp_rw [Fintype.prod_sum (fun v : Fin (M _) ↦ fun b ↦ (1:ℝ)/2 * f _ v b)]
  rw [Fintype.prod_sum]
  simp only [fair, prod_mul_distrib]

theorem fair_mass : (∑ s : Grid n M, fair s) = 1 := by
  have h := factor (M := M) (fun (_ : Fin n) _ _ ↦ 1)
  norm_num [Fintype.sum_bool] at h
  exact h

theorem first (t : Pick n M → Fin n → Bool) (b : Pick n M) :
    (∑ s, fair s * hit t b s) = ((1:ℝ)/2)^n := by
  unfold hit
  rw [factor (fun i j ↦ cell (b i) j (t b i))]
  have hs (i : Fin n) (j : Fin (M i)) :
      (∑ v, (1:ℝ)/2 * cell (b i) j (t b i) v) = if b i = j then 1/2 else 1 := by
    rw [Fintype.sum_bool]
    cases t b i <;> by_cases hi : b i = j <;> norm_num [cell, hi]
  simp_rw [hs]
  simp

theorem row_pair {m : ℕ} (a b : Fin m) (t u : Bool) :
    (∏ j, ∑ v, (1:ℝ)/2 * (cell a j t v * cell b j u v)) ≤
      ((1:ℝ)/2) * (1/2) * (if a = b then 2 else 1) := by
  by_cases h : a = b
  · subst b
    calc
      _ ≤ ∏ j : Fin m, if a = j then (1:ℝ)/2 else 1 := by
        refine prod_le_prod₀ ?_ ?_
        · intro j _
          rw [Fintype.sum_bool]
          unfold cell
          split_ifs <;> norm_num
        · intro j _
          rw [Fintype.sum_bool]
          cases t <;> cases u <;> by_cases hj : a = j <;> norm_num [cell, hj]
      _ = _ := by simp
  · have hs (j : Fin m) :
        (∑ v, (1:ℝ)/2 * (cell a j t v * cell b j u v)) =
        (if a = j then 1/2 else 1) * (if b = j then 1/2 else 1) := by
      rw [Fintype.sum_bool]
      by_cases ha : a = j
      · have hb : b ≠ j := fun h' ↦ h (ha.trans h'.symm)
        cases t <;> norm_num [cell, ha, hb]
      · cases u <;> by_cases hb : b = j <;> norm_num [cell, ha, hb]
    simp_rw [hs]
    rw [prod_mul_distrib]
    simp [h]

theorem second (t : Pick n M → Fin n → Bool) (b c : Pick n M) :
    (∑ s, fair s * (hit t b s * hit t c s)) ≤
      ((1:ℝ)/2)^n * ((1:ℝ)/2)^n * ∏ i, if b i = c i then 2 else 1 := by
  let f (i : Fin n) (j : Fin (M i)) (v : Bool) := cell (b i) j (t b i) v * cell (c i) j (t c i) v
  have hf := factor f
  simp only [f, prod_mul_distrib] at hf
  unfold hit
  rw [hf]
  calc
    _ ≤ ∏ i, ((1:ℝ)/2 * (1/2) * (if b i = c i then 2 else 1)) := by
      refine prod_le_prod₀ ?_ (fun i _ ↦ row_pair (b i) (c i) (t b i) (t c i))
      intro i _
      refine prod_nonneg fun j _ ↦ sum_nonneg fun v _ ↦ ?_
      unfold cell
      split_ifs <;> norm_num
    _ = _ := by rw [prod_mul_distrib, prod_mul_distrib]; simp

theorem overlap (b : Pick n M) :
    (∑ c : Pick n M, ∏ i, if b i = c i then (2:ℝ) else 1) = ∏ i, ((M i : ℝ)+1) := by
  rw [← Fintype.prod_sum (fun i j ↦ if b i = j then (2:ℝ) else 1)]
  have h (i : Fin n) (j : Fin (M i)) :
      (if b i = j then (2:ℝ) else 1) = 1 + (if b i = j then 1 else 0) := by
    split <;> norm_num
  simp [h, sum_add_distrib]

/-- A reciprocal moment bound, also valid when the denominator vanishes
at some outcomes. -/
theorem reciprocal {Ω : Type*} [Fintype Ω] (μ v z : Ω → ℝ) (p H : ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hv : ∀ s, 0 ≤ v s) (hz : ∀ s, v s ≤ z s)
    (hp : 0 < p) (hH : 0 < H)
    (h₁ : (∑ s, μ s * v s) = p)
    (h₂ : (∑ s, μ s * (v s * z s)) ≤ p*p*H) :
    1 / H ≤ ∑ s, μ s * (v s / z s) := by
  let A := p * H
  have point (s : Ω) : 2*A * v s ≤ v s * z s + A^2 * (v s / z s) := by
    rcases (hv s).eq_or_lt with hs|hs
    · rw [← hs]
      simp
    have hz' := hs.trans_le (hz s)
    apply (mul_le_mul_iff_left₀ hz').mp
    rw [add_mul, mul_assoc (A^2), div_mul_cancel₀ _ hz'.ne']
    linarith only [mul_nonneg (hv s) (sq_nonneg (A-z s))]
  have total : 2 * A * p ≤
      (∑ s, μ s * (v s * z s)) + A^2 * ∑ s, μ s * (v s / z s) := by
    conv_lhs => rhs; rw [← h₁]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    linarith only [mul_le_mul_of_nonneg_left (point s) (hμ s)]
  rw [div_le_iff₀ hH]
  apply (mul_le_mul_iff_right₀ (show 0 < p*p*H by positivity)).mp
  unfold A at total
  linarith only [total, h₂]

noncomputable def matchesCount (t : Pick n M → Fin n → Bool) (s : Grid n M) :=
  ∑ c, hit t c s

theorem selection (t : Pick n M → Fin n → Bool) (b : Pick n M) :
    1 / (∏ i, ((M i : ℝ)+1)) ≤ ∑ s, fair s * (hit t b s / matchesCount t s) := by
  refine reciprocal fair (hit t b) (matchesCount t) (((1:ℝ)/2)^n) _ fair_nn
    (hit_nn t b) (fun s ↦ single_le_sum (f := fun c ↦ hit t c s)
      (fun c _ ↦ hit_nn t c s) (mem_univ b)) (by positivity) (prod_pos fun _ _ ↦ by positivity) (first t b) ?_
  rw [← overlap b, mul_sum]
  simp only [matchesCount, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun c _ ↦ second t b c

theorem uniform {m : ℕ} (t : Pick n (fun _ ↦ m) → Fin n → Bool)
    (b : Pick n (fun _ ↦ m)) :
    1 / ((m:ℝ)+1)^n ≤ ∑ s, fair s * (hit t b s / matchesCount t s) := by
  simpa using selection t b

end GridSelection
