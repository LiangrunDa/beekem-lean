import Scratch.BeeKEMPPT.LayerWeight

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

namespace Feature
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]

/-- A sum over coordinates and an average over two independent rows. -/
theorem mixed_cs (a b : X → X → I → ℝ) :
    (𝔼 r, 𝔼 t, ∑ i, a r t i * b r t i)^2 ≤
      (𝔼 r, 𝔼 t, ∑ i, (a r t i)^2) * (𝔼 r, 𝔼 t, ∑ i, (b r t i)^2) := by
  let f := fun p : (X × X) × I => a p.1.1 p.1.2 p.2
  let g := fun p : (X × X) × I => b p.1.1 p.1.2 p.2
  have hy := expect_mul_sq_le_sq_mul_sq univ f g
  simp only [uniform_product, f, g] at hy
  simp only [← Fintype.card_mul_expect, ← mul_expect]
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)

variable (a : X → I → ℝ) (v : X → I → Y → ℝ)

def read (r : X) (y : Y) : ℝ := ∑ i, a r i * v r i y
def dot (r t : X) := 𝔼 y, read a v r y * read a v t y
def term (r t : X) (u : I × I) := a r u.1 * a t u.2

omit [Fintype X] in
theorem project (r t : X) :
    dot a v r t = ∑ u, term a r t u * Mass.vector v r t u := by
  simp only [dot,read,sum_mul_sum,term, Mass.vector, Fintype.sum_prod_type,
    expect_sum_comm,mul_expect]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => expect_congr rfl fun y _ => by ring

def mass := 𝔼 r, ∑ i, (a r i)^2

theorem term_sq :
    (𝔼 r, 𝔼 t, ∑ u, (term a r t u)^2) = mass a ^ 2 := by
  unfold mass
  rw [sq,expect_mul_expect]
  simp only [term,mul_pow,Fintype.sum_prod_type,sum_mul_sum]

theorem exact_sum :
    energy (read a v) = 𝔼 r, 𝔼 t, ∑ u,
       term a r t u * (dot a v r t * Mass.vector v r t u) := by
  rw [transpose]
  refine expect_congr rfl fun r _ => expect_congr rfl fun t _ => ?_
  change (dot a v r t)^2 = _
  rw [sq]
  conv_lhs => rhs; rw [project]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype X] in
theorem bound_dot [Nonempty Y] {M : ℝ} (hb : ∀ r y, |read a v r y| ≤ M)
    (r t : X) : |dot a v r t| ≤ M^2 := by
  refine (abs_expect_le _ _).trans ?_
  conv_rhs => rw [← Fintype.expect_const (ι := Y) (M^2)]
  refine expect_le_expect fun y _ => ?_
  rw [abs_mul,sq]
  exact mul_le_mul (hb r y) (hb t y) (abs_nonneg _) ((abs_nonneg _).trans (hb r y))

theorem estimate [Nonempty Y] {M : ℝ} (hb : ∀ r y, |read a v r y| ≤ M) :
    (energy (read a v))^2 ≤
      mass a ^ 2 * ((M ^ 2)^2 * Mass.power (fun _ _ => 1) v) := by
  rw [exact_sum]
  refine (mixed_cs (term a) (fun r t u => dot a v r t * Mass.vector v r t u)).trans ?_
  rw [term_sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Mass.swap]
  simp only [mul_expect,mul_sum,Mass.pairTerm,one_mul,mul_pow]
  refine expect_le_expect fun r _ => expect_le_expect fun t _ => sum_le_sum fun u _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (bound_dot a v hb r t) 2

end Feature

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
