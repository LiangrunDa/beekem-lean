import Scratch.BeeKEMPPT.LayerMean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

variable {C F Y : Type} [Fintype C] [Fintype F] [Fintype Y]

def energy (t : C → Y → ℝ) : ℝ :=
  𝔼 y, 𝔼 z, (𝔼 r, t r y * t r z)^2

theorem transpose (t : C → Y → ℝ) :
    energy t = 𝔼 r, 𝔼 r', (𝔼 y, t r y * t r' y)^2 := by
  let g := fun p : Y × Y => fun q : C × C =>
    (t q.1 p.1 * t q.1 p.2) * (t q.2 p.1 * t q.2 p.2)
  have h := expect_comm univ univ g
  simp only [uniform_product] at h
  simp only [energy, sq, expect_mul_expect]
  refine h.trans ?_
  exact expect_congr rfl fun r _ => expect_congr rfl fun r' _ =>
    expect_congr rfl fun y _ => expect_congr rfl fun z _ =>
      mul_mul_mul_comm (t r y) (t r z) (t r' y) (t r' z)

def collapse (s : C → F → Y → ℝ) (r : C) (y : Y) := 𝔼 d, s r d y
def shared (s : C → F → Y → ℝ) (p : C × F) (y : Y) := s p.1 p.2 y

theorem monotone [Nonempty F] (s : C → F → Y → ℝ) :
    energy (collapse s) ≤ energy (shared s) := by
  rw [transpose, transpose]
  simp only [uniform_product, shared]
  refine expect_le_expect fun r _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_le_expect fun t _ => ?_
  have h : (𝔼 y, collapse s r y * collapse s t y) =
      𝔼 p : F × F, 𝔼 y, s r p.1 y * s t p.2 y := by
    rw [expect_comm]
    simp only [uniform_product, collapse, expect_mul_expect]
  rw [h]
  have j := TrialTrace.mean_sq (fun p : F × F => 𝔼 y, s r p.1 y * s t p.2 y)
  simpa only [uniform_product] using j

theorem cost_sq [Nonempty Y] (s : C → F → Y → ℝ) :
    cost s ^ 2 ≤ energy (collapse s) := by
  let a := fun p : Y × Y => 𝔼 x, collapse s x p.1 * collapse s x p.2
  have h := TrialTrace.mean_sq (fun p => |a p|)
  simp only [sq_abs, uniform_product, a, collapse, expect_mul_expect] at h
  simpa only [energy, collapse, expect_mul_expect, cost] using h

theorem control [Nonempty C] (t : C → Y → ℝ) {M : ℝ} (ht : ∀ r y, |t r y| ≤ M) :
    energy t ≤ M^2 * TrialTrace.Cover.joint t := by
  unfold energy TrialTrace.Cover.joint
  simp only [mul_expect]
  refine expect_le_expect fun y _ => expect_le_expect fun y' _ => ?_
  have h : |𝔼 x, t x y * t x y'| ≤ M ^ 2 := by
    refine (abs_expect_le _ _).trans ?_
    conv_rhs => rw [← Fintype.expect_const (ι := C) (M ^ 2)]
    refine expect_le_expect fun x _ => ?_
    rw [abs_mul, sq]
    exact mul_le_mul (ht x y) (ht x y') (abs_nonneg _) ((abs_nonneg _).trans (ht x y))
  exact (sq_abs _).symm.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem retain [Nonempty Y] [Nonempty F] [Nonempty C]
    (s : C → F → Y → ℝ) {M : ℝ} (hs : ∀ r d y, |s r d y| ≤ M) :
    cost s ^ 2 ≤ M^2 * TrialTrace.Cover.joint (shared s) :=
  (cost_sq s).trans ((monotone s).trans
    (control (shared s) (M := M) fun p => hs p.1 p.2))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
