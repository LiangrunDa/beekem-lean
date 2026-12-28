module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace JointRows.Corners

open scoped BigOperators RealInnerProductSpace

variable {A X Q H : Type*} [Fintype A] [Fintype X] [Fintype Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def box (f : A → X → Q → ℝ) :=
  𝔼 a, 𝔼 q, 𝔼 r, (𝔼 x, f a x q * f a x r) ^ 2

def weighted (f : A → X → Q → ℝ) (u : A → X → H) (v : A → Q → H) :=
  𝔼 a, 𝔼 x, 𝔼 q, f a x q * ⟪u a x, v a q⟫

theorem box_nonneg (f : A → X → Q → ℝ) : 0 ≤ box f :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem transpose (f : X → Q → Q → ℝ) :
    (𝔼 x, 𝔼 q, 𝔼 r, f x q r) = 𝔼 q, 𝔼 r, 𝔼 x, f x q r := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _

theorem box_expand (f : A → X → Q → ℝ) :
    box f = 𝔼 a, 𝔼 x, 𝔼 q, 𝔼 r, 𝔼 y,
      f a x r * (f a y q * (f a y r * f a x q)) := by
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [transpose]
  refine Finset.expect_congr rfl fun q _ ↦ Finset.expect_congr rfl fun r _ ↦ ?_
  rw [sq, Fintype.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  ring

theorem jensen [Nonempty Q] (g : Q → ℝ) : (𝔼 q, g q) ^ 2 ≤ 𝔼 q, g q ^ 2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ g (fun _ ↦ 1)

theorem row_sq (g : Q → ℝ) (u : H) (v : Q → H) (hu : ‖u‖ ≤ 1) :
    (𝔼 q, g q * ⟪u, v q⟫) ^ 2 ≤
      𝔼 q, 𝔼 r, g q * g r * ⟪v q, v r⟫ := by
  let p := ((Fintype.card Q : ℝ)⁻¹) • ∑ q, g q • v q
  have eq (w : H) : ⟪w,p⟫ = 𝔼 q, g q * ⟪w,v q⟫ := by
    simp only [p, real_inner_smul_right, inner_sum, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
  rw [← eq]
  have le : |⟪u,p⟫| ≤ ‖p‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) le 2).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq, eq]
  refine Finset.expect_congr rfl fun q _ ↦ ?_
  rw [real_inner_comm,eq,Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

variable [Nonempty A] [Nonempty X] [Nonempty Q]

theorem weighted_pow (f : A → X → Q → ℝ) (u : A → X → H) (v : A → Q → H)
    (hu : ∀ a x, ‖u a x‖ ≤ 1) (hv : ∀ a q, ‖v a q‖ ≤ 1) :
    weighted f u v ^ 4 ≤ box f := by
  let t a q r := (𝔼 x, f a x q * f a x r) * ⟪v a q, v a r⟫
  have step : weighted f u v ^ 2 ≤ 𝔼 a, 𝔼 q, 𝔼 r, t a q r := by
    refine (jensen _).trans (Finset.expect_le_expect fun a _ ↦ ?_)
    refine (jensen _).trans ?_
    simp only [t,Finset.expect_mul]
    rw [← transpose]
    exact Finset.expect_le_expect fun x _ ↦ row_sq _ _ _ (hu a x)
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) step 2).trans ((jensen _).trans ?_)
  refine Finset.expect_le_expect fun a _ ↦ (jensen _).trans ?_
  refine Finset.expect_le_expect fun q _ ↦ (jensen _).trans ?_
  refine Finset.expect_le_expect fun r _ ↦ ?_
  have le := (abs_real_inner_le_norm (v a q) (v a r)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hv a q)).trans (hv a r))
  dsimp only [t]
  rw [mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) le 2).trans (by norm_num)

theorem avg_pow (f : A → X → Q → ℝ) :
    (𝔼 a, 𝔼 x, 𝔼 q, f a x q) ^ 4 ≤ box f := by
  simpa [weighted] using weighted_pow f (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1)
    (by simp) (by simp)

end JointRows.Corners

#print axioms JointRows.Corners.box_expand
#print axioms JointRows.Corners.weighted_pow
