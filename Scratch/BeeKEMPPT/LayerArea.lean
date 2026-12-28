import Scratch.BeeKEMPPT.LayerMass

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

namespace Mass
variable {R T Y : Type} [Fintype R] [Fintype T] [Fintype Y]
variable (p : R → T → ℝ) (h : R → T → Y → ℝ)

def area := 𝔼 r, ∑ t, 𝔼 y, (h r t y)^2

theorem area_nonneg : 0 ≤ area h :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem unit_le : power (fun _ _ => 1) h ≤ (area h)^2 := by
  rw [swap,area,sq,expect_mul_expect]
  refine expect_le_expect fun r _ => expect_le_expect fun t _ => ?_
  rw [Fintype.sum_prod_type,sum_mul_sum]
  simp only [pairTerm, vector,one_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    expect_mul_sq_le_sq_mul_sq univ (h r i) (h t j)

theorem price_sq [Nonempty Y] : price p h ^ 2 ≤ power p h := by
  have e := TrialTrace.mean_sq (fun a : Y × Y => |kernel p h a.1 a.2|)
  simpa only [uniform_product, sq_abs, price, power] using e

theorem price_four [Nonempty Y] :
    price p h ^ 4 ≤ power (fun r t => (p r t)^2) h * (area h)^2 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  have w := price_sq p h
  refine (pow_le_pow_left₀ (sq_nonneg _) w 2).trans ((interpolate p h).trans ?_)
  exact mul_le_mul_of_nonneg_left (unit_le h)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)

theorem power_price {M : ℝ} (bound : ∀ y t, |kernel p h y t| ≤ M) :
    power p h ≤ M * price p h := by
  simp only [power,price,mul_expect]
  refine expect_le_expect fun y _ => expect_le_expect fun z _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (bound y z) (abs_nonneg _)

omit [Fintype R] [Fintype T] [Fintype Y] in
theorem fourth {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (u V b : Ω → ℝ) (hu : ∀ a, 0 ≤ u a)
    (nn : ∀ a, 0 ≤ V a) (hb : ∀ a, 0 ≤ b a)
    (bound : ∀ a, (u a)^4 ≤ V a * (b a)^2) :
    (𝔼 a, u a)^4 ≤ (𝔼 a, V a) * (𝔼 a, b a)^2 := by
  have step (a : Ω) :
      u a ≤ √(√(V a)) * √(b a) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    conv_rhs =>
      rw [mul_pow, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (nn a), pow_mul, Real.sq_sqrt (hb a)]
    exact bound a
  have hs : 0 ≤ 𝔼 a, u a :=
    expect_nonneg fun a _ => hu a
  have cs := expect_mul_sq_le_sq_mul_sq univ
    (fun a => √(√(V a))) (fun a => √(b a))
  simp only [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hb _)] at cs
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ hs
    (expect_le_expect fun a _ => step a) 2).trans cs) 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [Real.sq_sqrt (nn _)] using TrialTrace.mean_sq (fun a => √(V a))

theorem averaged {Ω : Type} [Fintype Ω] [Nonempty Ω] [Nonempty Y]
    (w : Ω → R → T → ℝ) (f : Ω → R → T → Y → ℝ) :
    (𝔼 a, price (w a) (f a)) ^ 4 ≤
      (𝔼 a, power (fun r t => (w a r t)^2) (f a)) * (𝔼 a, area (f a))^2 := by
  refine fourth _ _ _ (fun _ => ?_) (fun _ => ?_) (fun a => area_nonneg (f a))
    (fun a => price_four (w a) (f a))
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

end Mass

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
