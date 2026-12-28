import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted combination of marginal simulation rules, GATE_CAPACITY.md (4). -/

namespace GateCapacity

open Finset

variable {G A : Type*} [Fintype G] [DecidableEq G] [Fintype A]

/-- The entire charge of one coordinate is paid by residuals. An action a
charges the observation src a and passes a mixture of demands to earlier
observations. Inputs can be represented by a rule of zero cost and zero mix. -/
theorem one (src : A → G) (mix : A → G → ℝ) (w : A → ℝ)
    (J : G → ℝ) (r : A → ℝ) (out : G)
    (hw : ∀ a, 0 ≤ w a)
    (flow : ∀ g, (∑ a, if src a = g then w a else 0) =
        (if out = g then 1 else 0) + ∑ a, w a * mix a g)
    (step : ∀ a, J (src a) ≤ (∑ g, mix a g * J g) + r a) :
    J out ≤ ∑ a, w a * r a := by
  have hf (g : G) : (∑ a, (if src a = g then w a else 0) * J g) =
      (if out = g then 1 else 0) * J g + ∑ a, w a * (mix a g * J g) := by
    simp only [← mul_assoc, ← sum_mul, flow, add_mul]
  have hh := sum_congr (s₁ := univ) rfl fun g _ ↦ hf g
  rw [sum_comm, sum_add_distrib, sum_comm (f := fun g a ↦ w a * (mix a g * J g))] at hh
  simp only [ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum] at hh
  have hv := sum_le_sum (s := univ) fun a _ ↦ mul_le_mul_of_nonneg_left (step a) (hw a)
  simp only [mul_add, sum_add_distrib] at hv
  linarith

/-- Sum over coordinates. Shared rules are paid at the maximum load rather
than once per outgoing edge. No relation between the different routes is needed. -/
theorem shared {I : Type*} [Fintype I] (src : A → G) (mix : A → G → ℝ)
    (w : I → A → ℝ) (J : I → G → ℝ) (r : I → A → ℝ) (out : I → G)
    (cap upper : A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (flow : ∀ i g, (∑ a, if src a = g then w i a else 0) =
        (if out i = g then 1 else 0) + ∑ a, w i a * mix a g)
    (step : ∀ i a, J i (src a) ≤ (∑ g, mix a g * J i g) + r i a)
    (hr : ∀ i a, 0 ≤ r i a) (hc : ∀ a, ∑ i, r i a ≤ cap a)
    (hu : ∀ a, 0 ≤ upper a) (hload : ∀ i a, w i a ≤ upper a) :
    ∑ i, J i (out i) ≤ ∑ a, upper a * cap a := by
  calc
    _ ≤ ∑ i, ∑ a, w i a * r i a :=
      sum_le_sum fun i _ ↦ one src mix (w i) (J i) (r i) (out i) (hw i) (flow i) (step i)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      calc
        _ ≤ ∑ i, upper a * r i a :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hload i a) (hr i a)
        _ ≤ upper a * cap a := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hc a) (hu a)

end GateCapacity
