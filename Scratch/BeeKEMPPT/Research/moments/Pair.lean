import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! Weighted bound from the common pair moments in SHARED.md, Section 2. -/

namespace LocalMoments

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive moment matrix with identity second moments controls every weighted sum
of the first moments. The index none denotes the constant monomial. -/
theorem weighted_pair_bound (M : Matrix (Option ι) (Option ι) ℝ) (h : M.PosSemidef)
    (h0 : M none none = 1)
    (hp : ∀ i j, M (some i) (some j) = if i = j then 1 else 0) (w : ι → ℝ) :
    (∑ i, w i * M none (some i)) ^ 2 ≤ ∑ i, w i ^ 2 := by
  let c := ∑ i, w i * M none (some i)
  let z : Option ι → ℝ := fun o ↦ o.elim (-c) w
  have hnone : (M *ᵥ z) none = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, z, h0, c, mul_comm]
  have hsome (i : ι) : (M *ᵥ z) (some i) = M none (some i) * (-c) + w i := by
    have he : M (some i) none = M none (some i) := by
      simpa using h.isHermitian.apply none (some i)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, z, he, hp]
  have hn := h.dotProduct_mulVec_nonneg z
  rw [dotProduct, Fintype.sum_option] at hn
  simp only [hnone, hsome, Pi.star_apply, star_trivial, mul_zero, zero_add] at hn
  have he : ∑ i, z (some i) * (M none (some i) * (-c) + w i) =
      (∑ i, w i ^ 2) - c ^ 2 := by
    calc
      _ = ∑ i, (w i ^ 2 - w i * M none (some i) * c) := by
        apply Finset.sum_congr rfl
        intro i _
        change w i * _ = _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq c]
  rw [he] at hn
  exact sub_nonneg.mp hn

/-- Specialization to the unnormalized sum of the t first moments. -/
theorem pair_bound (M : Matrix (Option ι) (Option ι) ℝ) (h : M.PosSemidef)
    (h0 : M none none = 1)
    (hp : ∀ i j, M (some i) (some j) = if i = j then 1 else 0) :
    (∑ i, M none (some i)) ^ 2 ≤ (Fintype.card ι : ℝ) := by
  simpa using weighted_pair_bound M h h0 hp (fun _ ↦ 1)

end LocalMoments
