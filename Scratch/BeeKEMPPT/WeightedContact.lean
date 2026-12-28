import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring
open scoped BigOperators
open Finset

namespace BeeKEM.WeightedContact

noncomputable section

theorem mean_abs_sq {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, |f x|)^2 ≤ 𝔼 x, (f x)^2 := by
  simpa only [one_mul, one_pow, Fintype.expect_one, sq_abs] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun x => |f x|)

variable {Y F Ω : Type} [Fintype Y] [Fintype F] [Fintype Ω]

def gram (d : Y → F → ℝ) (y z : Y) : ℝ := 𝔼 f, d y f * d z f

def four (d : Y → F → ℝ) : ℝ := 𝔼 y, 𝔼 z, gram d y z ^ 2

theorem four_eq (d : Y → F → ℝ) :
    four d = 𝔼 y, 𝔼 z, 𝔼 f, 𝔼 g,
      (d y f * d z f) * (d y g * d z g) := by
  simp only [four, gram, sq, Fintype.expect_mul_expect]

theorem expand (d : Y → F → ℝ) (w : Y → ℝ) :
    (𝔼 f, (𝔼 y, w y * d y f)^2) =
      𝔼 y, 𝔼 z, (w y * w z) * gram d y z := by
  simp only [sq, Fintype.expect_mul_expect]
  simp only [gram, Finset.mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  apply expect_congr rfl
  intro f _
  ring

theorem contraction {v u a : ℝ} (hv : |v| ≤ 1) (hu : |u| ≤ 1) :
    v * u * a ≤ |a| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul hv hu (abs_nonneg _) zero_le_one).trans (one_mul (1 : ℝ)).le)
    (abs_nonneg a)).trans (one_mul |a|).le

variable [Nonempty Y] [Nonempty F] [Nonempty Ω]

theorem fourth (d : Y → F → ℝ) (w : Y → ℝ) (hw : ∀ y, |w y| ≤ 1) :
    (𝔼 f, |𝔼 y, w y * d y f|)^4 ≤ four d := by
  have step : (𝔼 f, |𝔼 y, w y * d y f|)^2 ≤ 𝔼 y, 𝔼 z, |gram d y z| := by
    refine (mean_abs_sq _).trans ?_
    rw [expand]
    exact expect_le_expect fun y _ => expect_le_expect fun z _ =>
      contraction (hw y) (hw z)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine ((sq_le_sq₀ (sq_nonneg _) (expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => abs_nonneg _)).2 step).trans ?_
  have h := mean_abs_sq (fun y => 𝔼 z, |gram d y z|)
  have nn (y : Y) : 0 ≤ 𝔼 z, |gram d y z| := expect_nonneg fun _ _ => abs_nonneg _
  simp only [abs_of_nonneg (nn _)] at h
  exact h.trans (expect_le_expect fun y _ => mean_abs_sq (gram d y))

theorem mean_fourth (a : Ω → ℝ) (ha : ∀ s, 0 ≤ a s) :
    (𝔼 s, a s)^4 ≤ 𝔼 s, a s ^ 4 := by
  have h := mean_abs_sq a
  simp only [abs_of_nonneg (ha _)] at h
  have g := mean_abs_sq (fun s => a s ^ 2)
  simp only [abs_of_nonneg (sq_nonneg (a _))] at g
  simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  exact ((sq_le_sq₀ (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)).2 h).trans g

theorem weighted (d : Ω → Y → F → ℝ) (w : Ω → Y → ℝ) (hw : ∀ s y, |w s y| ≤ 1) :
    (𝔼 s, 𝔼 f, |𝔼 y, w s y * d s y f|)^4 ≤
      𝔼 s, 𝔼 y, 𝔼 z, 𝔼 f, 𝔼 g, (d s y f * d s z f) * (d s y g * d s z g) := by
  refine (mean_fourth _ (fun _ => expect_nonneg fun _ _ => abs_nonneg _)).trans ?_
  apply expect_le_expect
  intro s _
  rw [← four_eq]
  exact fourth (d s) (w s) (hw s)

end

end BeeKEM.WeightedContact
