import Scratch.BeeKEMPPT.Research.matrix.JointScalar
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Cslib Turing.MultiTapeTM ComputableInPolyTime Filter
open scoped NNReal Topology

def count (B : ℕ → ℕ) (j z : ℕ) := (B z+1) * ((z+1)^(j+1))^2

theorem count_time {B : ℕ → ℕ} (time : ComputableInPolyTime B encUnary encUnary) (j : ℕ) :
    ComputableInPolyTime (count B j) encUnary encUnary :=
  unary_mul' (unary_add' time (.const 1))
    ((unary_pow 2).comp ((unary_pow (j+1)).comp (unary_add' id' (.const 1))))

theorem positive (B : ℕ → ℕ) (j z : ℕ) : 0 < count B j z := by unfold count; positivity

theorem rate (B : ℕ → ℕ) (j z : ℕ) :
    (z:ℝ)^j * Real.sqrt ((B z : ℝ) / count B j z) ≤ 1 / ((z:ℝ)+1) := by
  have h : Real.sqrt ((B z : ℝ) / count B j z) ≤ 1 / ((z:ℝ)+1)^(j+1) := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    simp only [count, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, div_pow, one_pow]
    field_simp
    linarith
  calc
    _ ≤ ((z:ℝ)+1)^j * (1 / ((z:ℝ)+1)^(j+1)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) j) h (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

def excess (target main : ℕ → ℝ) (z : ℕ) := (target z - main z).toNNReal

theorem absorb {B : ℕ → ℕ} (time : ComputableInPolyTime B encUnary encUnary)
    (target main : ℕ → ℝ)
    (estimate : ∀ k : ℕ → ℕ, ComputableInPolyTime k encUnary encUnary → (∀ z, 0 < k z) →
      ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
        ∀ z, target z ≤ main z + Real.sqrt ((B z : ℝ) / k z) + ε z) :
    Crypto.Negligible (excess target main) := by
  apply Crypto.negligible_iff_coe.mpr
  intro j
  obtain ⟨ε,small,ok⟩ := estimate _ (count_time time j) (positive B j)
  have lim : Tendsto (fun z : ℕ ↦ 1 / ((z:ℝ)+1) + (z:ℝ)^j * ε z) atTop (𝓝 0) := by
    simpa only [zero_add] using tendsto_one_div_add_atTop_nhds_zero_nat.add
      (Crypto.negligible_iff_coe.mp small j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ ↦ by positivity) fun z ↦ ?_
  have bound : (excess target main z : ℝ) ≤ Real.sqrt ((B z : ℝ) / count B j z) + ε z := by
    rw [excess, Real.coe_toNNReal']
    apply max_le
    · linarith [ok z]
    · positivity
  exact (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (z:ℝ)^j)).trans
    (by rw [mul_add]; exact add_le_add (rate B j z) le_rfl)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
