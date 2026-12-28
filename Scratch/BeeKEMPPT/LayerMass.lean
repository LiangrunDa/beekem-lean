import Scratch.BeeKEMPPT.LayerGram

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

def kernel (y z : Y) := 𝔼 r, ∑ t, p r t * (h r t y * h r t z)

def power := 𝔼 y, 𝔼 z, (kernel p h y z)^2
def price := 𝔼 y, 𝔼 z, |kernel p h y z|

def vector (r r' : R) (u : T × T) :=
  𝔼 y, h r u.1 y * h r' u.2 y

def pairTerm (r r' : R) (u : T × T) :=
  (p r u.1 * p r' u.2) * (vector h r r' u)^2

theorem swap :
    power p h = 𝔼 r, 𝔼 r', ∑ u : T × T, pairTerm p h r r' u := by
  let b := fun r y z => ∑ t, p r t * (h r t y * h r t z)
  have g := expect_comm (univ : Finset (Y × Y)) (univ : Finset (R × R))
      (fun a c => b c.1 a.1 a.2 * b c.2 a.1 a.2)
  simp only [uniform_product] at g
  unfold power kernel
  simp only [sq, expect_mul_expect]
  refine g.trans ?_
  refine expect_congr rfl fun r _ => expect_congr rfl fun r' _ => ?_
  simp only [b, sum_mul_sum, pairTerm, vector, sq, expect_mul_expect, Fintype.sum_prod_type, expect_sum_comm]
  simp only [mul_expect]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => expect_congr rfl fun y _ =>
    expect_congr rfl fun z _ => by ring

abbrev Index (R T : Type) := (R × R) × (T × T)

def coeff (w : Index R T) := p w.1.1 w.2.1 * p w.1.2 w.2.2 * vector h w.1.1 w.1.2 w.2

theorem dot (a b : R → T → ℝ) :
    power (fun r t => a r t * b r t) h =
      (Fintype.card (T × T) : ℝ) * 𝔼 w, coeff a h w * coeff b h w := by
  rw [swap, uniform_product, uniform_product, mul_expect]
  refine expect_congr rfl fun r _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun r' _ => ?_
  rw [Fintype.card_mul_expect]
  refine sum_congr rfl fun t _ => ?_
  simp only [pairTerm, coeff]
  ring

theorem interpolate :
    (power p h)^2 ≤ power (fun r t => (p r t)^2) h * power (fun _ _ => 1) h := by
  have h₁ := dot h p (fun _ _ => 1)
  have h₂ := dot h p p
  have h₃ := dot h (fun _ _ => 1) (fun _ _ => 1)
  simp only [mul_one] at h₁
  simp only [← sq] at h₂
  simp only [one_pow, ← sq] at h₃
  rw [h₁,h₂,h₃,mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (expect_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

end Mass

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
