import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.OnlineSign
open Finset
open scoped BigOperators

variable {X Ω Y : Type*} {k : ℕ}

def Fair [Fintype X] [Fintype Ω] (raw : X → Y × Bool) (draw : Ω → Y) : Prop :=
  ∀ f : Y → Bool → ℝ, (𝔼 x, f (raw x).1 (raw x).2) = 𝔼 w, 𝔼 b, f (draw w) b

theorem fair_relabel [Fintype Ω] (draw : Ω → Y) (e : Bool → Ω ≃ Ω) :
    Fair (fun p : Ω × Bool ↦ (draw (e p.2 p.1), p.2)) draw := by
  intro f
  rw [← univ_product_univ, expect_product, expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun b _ ↦ ?_
  exact Fintype.expect_equiv (e b) _ _ (fun _ ↦ rfl)

theorem fair_pair [Fintype Ω] (draw : Ω → Y) :
    Fair (fun p : Ω × Bool ↦ (draw p.1, p.2)) draw :=
  fair_relabel draw (fun _ ↦ Equiv.refl _)

def first (raw : X → Y × Bool) (t : Y → Bool) :
    (k : ℕ) → (Fin k → X) → Option Y
  | 0, _ => none
  | k+1, z =>
    let p := raw (z 0)
    if p.2 = t p.1 then some p.1 else first raw t k (fun i ↦ z i.succ)

noncomputable def miss (k : ℕ) : ℝ := (1/2 : ℝ)^k

theorem miss_range (k : ℕ) : 0 ≤ miss k ∧ miss k ≤ 1 :=
  ⟨pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _,
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩

theorem split_head [Fintype X] (f : (Fin (k+1) → X) → ℝ) :
    (𝔼 z, f z) = 𝔼 zs : Fin k → X, 𝔼 x, f (Fin.cons x zs) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) ↦ X)
  have h := (Fintype.expect_equiv e (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl)).symm
  rw [← univ_product_univ, expect_product, expect_comm] at h
  exact h

variable [Fintype X] [Fintype Ω] [Nonempty X] [Nonempty Ω]
    {raw : X → Y × Bool} {draw : Ω → Y}

omit [Nonempty X] in
private theorem fair_choice (h : Fair raw draw) (t : Y → Bool) (f : Option Y → ℝ)
    (fallback : Option Y) :
    (𝔼 x, f (if (raw x).2 = t (raw x).1 then some (raw x).1 else fallback)) =
      ((𝔼 w, f (some (draw w))) + f fallback) / 2 := by
  rw [h (fun y b ↦ f (if b = t y then some y else fallback))]
  have half (y : Y) : (𝔼 b, f (if b = t y then some y else fallback)) =
      (f (some y) + f fallback) / 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    cases t y <;> simp [add_comm]
  simp only [half, ← expect_div, expect_add_distrib, Fintype.expect_const]

theorem first_law (h : Fair raw draw) (t : Y → Bool) (k : ℕ) (f : Option Y → ℝ) :
    (𝔼 z, f (first raw t k z)) =
      (1 - miss k) * (𝔼 w, f (some (draw w))) + miss k * f none := by
  induction k with
  | zero => simp [first, miss]
  | succ k ih =>
    rw [split_head]
    simp only [first, Fin.cons_zero, Fin.cons_succ, fair_choice h t f, ← expect_div,
      expect_add_distrib, Fintype.expect_const, ih]
    rw [show miss (k+1) = miss k * (1/2) by rw [miss, miss, pow_succ]]
    ring

theorem first_timeout (h : Fair raw draw) (t : Y → Bool) (k : ℕ) :
    (𝔼 z, if (first raw t k z).isNone then (1:ℝ) else 0) = miss k := by
  simpa using first_law h t k (fun y ↦ if y.isNone then 1 else 0)

theorem first_selected (h : Fair raw draw) (t : Y → Bool) (k : ℕ) (f : Y → ℝ) :
    (𝔼 z, (first raw t k z).elim 0 f) = (1-miss k) * 𝔼 w, f (draw w) := by
  simpa using first_law h t k (fun y ↦ y.elim 0 f)

end Proofs.BeeKEM.Security.OnlineSign
