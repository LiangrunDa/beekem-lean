import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

namespace BeeKEM.Research.Transport.GroupContact

open scoped BigOperators
open Finset

noncomputable section

variable {G Y F Ω : Type} [Group G] [Fintype G] [Fintype Y] [Fintype F] [Fintype Ω]

private theorem cs {X : Type} [Fintype X] [Nonempty X] (v : X → ℝ) :
    (𝔼 x, |v x|)^2 ≤ 𝔼 x, (v x)^2 := by
  simpa only [one_mul, one_pow, Fintype.expect_one, sq_abs] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun x => |v x|)

def gram (D : Y → F → G → ℝ) (y y' : Y) (q : G) : ℝ :=
  𝔼 f, ∑ x, D y f (q * x) * D y' f x

def four (D : Y → F → G → ℝ) : ℝ :=
  𝔼 y, 𝔼 y', ∑ q, (gram D y y' q)^2

omit [Fintype Y] [Fintype F] in
private theorem shift (D : Y → F → G → ℝ) (a : Y → G) (y y' : Y) (f : F) :
    ∑ b, D y f (a y * b) * D y' f (a y' * b) =
    ∑ x, D y f ((a y * (a y')⁻¹) * x) * D y' f x := by
  simpa only [Equiv.coe_mulLeft, mul_assoc, inv_mul_cancel_left] using
    Equiv.sum_comp (Equiv.mulLeft (a y'))
      (fun x => D y f ((a y * (a y')⁻¹) * x) * D y' f x)

theorem expand (D : Y → F → G → ℝ) (w : Y → ℝ) (a : Y → G) :
    (𝔼 f, ∑ b, (𝔼 y, w y * D y f (a y * b))^2) =
      𝔼 y, 𝔼 y', (w y * w y') * gram D y y' (a y * (a y')⁻¹) := by
  simp only [sq, Fintype.expect_mul_expect]
  simp only [← Finset.expect_sum_comm]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y' _ => ?_
  simp only [gram, Finset.mul_expect]
  refine expect_congr rfl fun f _ => ?_
  rw [← shift D a y y' f, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem four_eq [DecidableEq G] (D : Y → F → G → ℝ) :
    four D = 𝔼 y, 𝔼 y', 𝔼 f, 𝔼 f', ∑ x, ∑ x', ∑ p, ∑ s,
      if p * x⁻¹ * x' * s⁻¹ = 1
      then (D y f p * D y' f x) * (D y f' s * D y' f' x') else 0 := by
  simp only [four, gram, sq, Fintype.expect_mul_expect]
  simp only [← Finset.expect_sum_comm, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine expect_congr rfl fun y _ => expect_congr rfl fun y' _ =>
    expect_congr rfl fun f _ => expect_congr rfl fun f' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  simp only [mul_inv_eq_one, sum_ite_eq, mem_univ, ite_true]
  simpa only [Equiv.coe_mulRight, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using
    Equiv.sum_comp (Equiv.mulRight x)
      (fun p => (D y f p * D y' f x) * (D y f' (p * x⁻¹ * x') * D y' f' x'))

variable [Nonempty Y]

theorem all_columns (D : Y → F → G → ℝ) (w : Y → ℝ) (hw : ∀ y, |w y| ≤ 1)
    (a : Y → G) :
    (𝔼 f, ∑ x, (𝔼 y, w y * D y f (a y * x))^2)^2 ≤ four D := by
  have h₀ : (𝔼 f, ∑ x, (𝔼 y, w y * D y f (a y * x))^2) ≤
      𝔼 y, 𝔼 y', |gram D y y' (a y * (a y')⁻¹)| := by
    rw [expand]
    refine expect_le_expect fun y _ => expect_le_expect fun y' _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul (hw y) (hw y') (abs_nonneg _) zero_le_one).trans (one_mul _).le)
      (abs_nonneg _)).trans (one_mul _).le
  refine ((sq_le_sq₀ (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => abs_nonneg _)).2 h₀).trans ?_
  have h₁ := cs (fun y => 𝔼 y', |gram D y y' (a y * (a y')⁻¹)|)
  have nn (y : Y) : 0 ≤ 𝔼 y', |gram D y y' (a y * (a y')⁻¹)| :=
    expect_nonneg fun _ _ => abs_nonneg _
  simp only [abs_of_nonneg (nn _)] at h₁
  refine h₁.trans (expect_le_expect fun y _ => (cs _).trans ?_)
  exact expect_le_expect fun y' _ =>
    single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (a y * (a y')⁻¹))

variable [Nonempty F]

theorem group_fourth (D : Y → F → G → ℝ) (w : Y → ℝ) (hw : ∀ y, |w y| ≤ 1)
    (a : Y → G) (b : F → G) :
    (𝔼 f, |𝔼 y, w y * D y f (a y * (b f)⁻¹)|)^4 ≤ four D := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine le_trans ?_ (all_columns D w hw a)
  refine (sq_le_sq₀ (sq_nonneg _) (expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)).2 ?_
  refine (cs _).trans ?_
  exact expect_le_expect fun f _ =>
    single_le_sum (fun x _ => sq_nonneg (𝔼 y, w y * D y f (a y * x))) (mem_univ ((b f)⁻¹))

theorem weighted [Nonempty Ω] [DecidableEq G] (D : Ω → Y → F → G → ℝ)
    (w : Ω → Y → ℝ) (hw : ∀ o y, |w o y| ≤ 1)
    (a : Ω → Y → G) (b : Ω → F → G) :
    (𝔼 o, 𝔼 f, |𝔼 y, w o y * D o y f (a o y * (b o f)⁻¹)|)^4 ≤
      𝔼 o, 𝔼 y, 𝔼 y', 𝔼 f, 𝔼 f', ∑ x, ∑ x', ∑ p, ∑ s,
        if p * x⁻¹ * x' * s⁻¹ = 1
        then (D o y f p * D o y' f x) * (D o y f' s * D o y' f' x') else 0 := by
  let j := fun o => 𝔼 f, |𝔼 y, w o y * D o y f (a o y * (b o f)⁻¹)|
  have nn (o : Ω) : 0 ≤ j o := expect_nonneg fun _ _ => abs_nonneg _
  have h := cs j
  have h' := cs (fun o => j o ^ 2)
  simp only [abs_of_nonneg (nn _)] at h
  simp only [abs_of_nonneg (sq_nonneg (j _))] at h'
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine ((sq_le_sq₀ (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)).2 h).trans ?_
  refine h'.trans (expect_le_expect fun o _ => ?_)
  rw [← four_eq, ← pow_mul]
  exact group_fourth (D o) (w o) (hw o) (a o) (b o)

end

end BeeKEM.Research.Transport.GroupContact
