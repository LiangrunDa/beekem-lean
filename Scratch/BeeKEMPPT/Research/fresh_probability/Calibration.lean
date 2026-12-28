import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace BeeKEM.Research.FreshProbability.Calibration

open scoped BigOperators
noncomputable section

variable {I E F : Type} [Fintype I] [Fintype E] [Fintype F]

def ip (x y : E → ℝ) : ℝ := ∑ k, x k * y k

def pair (s : I → ℝ) (g : I → E → ℝ) : ℝ :=
  𝔼 i, 𝔼 j, s i * s j * ip (g i) (g j)

theorem two_calls (s : I → ℝ) (g : I → E → ℝ) :
    pair s g = ∑ k, (𝔼 i, s i * g i k)^2 := by
  simp only [pair, ip, Finset.mul_sum, Finset.expect_sum_comm,
    sq, Finset.expect_mul_expect]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.expect_congr rfl fun i _ ↦
    Finset.expect_congr rfl fun j _ ↦ ?_
  ring

theorem quadrant (s : I → ℝ) (g : I → E → ℝ) (w : E → ℝ) (a : ℝ) (ha : 0 < a) :
    |𝔼 i, s i * ip (g i) w| ≤ a * ip w w + pair s g / (4*a) := by
  rw [two_calls]
  simp only [ip, Finset.mul_sum, Finset.expect_sum_comm, ← mul_assoc,
    ← Finset.expect_mul, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  let x := 𝔼 i, s i * g i k
  rw [← div_eq_mul_inv]
  change |x * w k| ≤ a * w k * w k + x ^ 2 / (4*a)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  rcases le_total 0 (x * w k) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (2*a*w k - x)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (2*a*w k + x)]

def loss (h : I → ℝ) (L : I → E → ℝ) (R : I → F → ℝ)
    (u : E → ℝ) (v : F → ℝ) (a : ℝ) : ℝ :=
  (𝔼 i, |h i - ip (L i) u - ip (R i) v|) + a * (ip u u + ip v v)

theorem combined (s h : I → ℝ) (hs : ∀ i, |s i| = 1)
    (L : I → E → ℝ) (R : I → F → ℝ) (u : E → ℝ) (v : F → ℝ)
    (a J : ℝ) (ha : 0 < a) (cap : |𝔼 i, s i * h i| ≤ J) :
    |𝔼 i, s i * h i| ≤
      J - max 0 (max 0 (J - pair s L / (4*a)) - loss h L R u v a) +
        pair s R / (4*a) := by
  have rp : 0 ≤ pair s R / (4*a) := by
    rw [two_calls]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hp : 0 ≤ loss h L R u v a := by
    have en (w : E → ℝ) : 0 ≤ ip w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have fn (w : F → ℝ) : 0 ≤ ip w w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact add_nonneg (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg ha.le (add_nonneg (en u) (fn v)))
  have err := Finset.abs_expect_le Finset.univ
    (fun i ↦ s i * (h i - ip (L i) u - ip (R i) v))
  simp only [abs_mul, hs, one_mul] at err
  simp only [mul_sub, Finset.expect_sub_distrib] at err
  have bound : |𝔼 i, s i * h i| ≤
      loss h L R u v a + pair s L / (4*a) + pair s R / (4*a) := by
    have ll := abs_le.mp (quadrant s L u a ha)
    have rr := abs_le.mp (quadrant s R v a ha)
    have ee := abs_le.mp err
    unfold loss
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 (J - pair s L / (4*a)) with h₁ | h₁
  · rw [max_eq_right h₁]
    rcases le_total 0 (J - pair s L / (4*a) - loss h L R u v a) with h₂ | h₂
    · rw [max_eq_right h₂]
      linarith
    · rw [max_eq_left h₂]
      linarith
  · rw [max_eq_left h₁, max_eq_left (sub_nonpos.mpr hp)]
    linarith

#print axioms two_calls
#print axioms quadrant
#print axioms combined

end
end BeeKEM.Research.FreshProbability.Calibration
