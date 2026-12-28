import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.SignedAnchor
open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]
    (σ : V → ℝ) (r : V → I → ℝ) (δ : ℝ) (A : I → V) (G : V → Bool)

def coeff (i : I) := ∑ v, r v i * σ v

def Good : Prop := ∀ i, |coeff σ r i| ≤ δ

def correction (v : V) := ∑ i, if A i = v then coeff σ r i else 0

def localWeight (v : V) : ℝ :=
  if Good σ r δ then (if G v then σ v else 0) - correction σ r A v else 0

def charge (v : V) := ∑ i, if A i = v then δ else 0

theorem annihilate (φ : V → ℝ)
    (repr : ∀ v, (∑ i, r v i * φ (A i)) = if G v then φ v else 0) :
    ∑ v, localWeight σ r δ A G v * φ v = 0 := by
  by_cases h : Good σ r δ
  · have left : (∑ v, (if G v then σ v else 0) * φ v) =
        ∑ i, coeff σ r i * φ (A i) := by
      simp only [coeff, sum_mul]
      rw [sum_comm (s := (univ : Finset I))]
      refine sum_congr rfl fun v _ ↦ ?_
      calc
        _ = σ v * (∑ i, r v i * φ (A i)) := by
          rw [repr]
          split <;> simp
        _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
    have right : (∑ v, correction σ r A v * φ v) =
        ∑ i, coeff σ r i * φ (A i) := by
      simp only [correction, sum_mul]
      rw [sum_comm]
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp only [localWeight, ite_eq_left h, sub_mul, sum_sub_distrib, left, right, sub_self]
  · simp [localWeight, h]

omit [Fintype V] in
theorem charge_nonneg (hδ : 0 ≤ δ) (v : V) : 0 ≤ charge δ A v :=
  sum_nonneg fun _ _ ↦ by split <;> simp [hδ]

theorem charge_mass : ∑ v, charge δ A v = (Fintype.card I:ℝ) * δ := by
  unfold charge
  rw [sum_comm]
  simp [sum_ite_eq]

theorem correction_le (h : Good σ r δ) (v : V) :
    |correction σ r A v| ≤ charge δ A v := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  split
  · exact h i
  · exact abs_zero.le

theorem local_dominate {μ : V → ℝ} (bound : ∀ v, |σ v| ≤ μ v) (hδ : 0 ≤ δ) (v : V) :
    |localWeight σ r δ A G v| ≤ μ v + charge δ A v := by
  have hv := (abs_nonneg _).trans (bound v)
  unfold localWeight
  split
  next h =>
    refine (abs_sub _ _).trans (add_le_add ?_ (correction_le σ r δ A h v))
    split
    · exact bound v
    · exact abs_zero.le.trans hv
  · rw [abs_zero]
    exact add_nonneg hv (charge_nonneg δ A hδ v)

theorem local_error {μ : V → ℝ} (bound : ∀ v, |σ v| ≤ μ v) (hδ : 0 ≤ δ) (v : V) :
    |localWeight σ r δ A G v - σ v| ≤
      (if G v then 0 else μ v) + (if Good σ r δ then 0 else μ v) + charge δ A v := by
  have hv := (abs_nonneg _).trans (bound v)
  by_cases h : Good σ r δ
  · simp only [localWeight, ite_eq_left h, add_zero]
    rw [sub_right_comm]
    refine (abs_sub _ _).trans (add_le_add ?_ (correction_le σ r δ A h v))
    split
    · simp
    · simpa only [zero_sub, abs_neg] using bound v
  · simp only [localWeight, ite_eq_right h, zero_sub, abs_neg]
    refine (bound v).trans (le_add_of_le_of_nonneg ?_ (charge_nonneg δ A hδ v))
    exact le_add_of_nonneg_left (by split <;> simp [hv])

end Proofs.BeeKEM.Security.SignedAnchor
