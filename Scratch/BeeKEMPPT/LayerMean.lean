import Scratch.BeeKEMPPT.LayerBlocks

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

variable {C F Y : Type} [Fintype C] [Fintype F] [Fintype Y]

/-- Each of the two label tests reuses C and redraws its own F. -/
def cost (s : C → F → Y → ℝ) : ℝ :=
  𝔼 y, 𝔼 y', |𝔼 r, 𝔼 d, 𝔼 e, s r d y * s r e y'|

def vote (s : C → F → Y → ℝ) (u : Y → ℝ) (r : C) (d : F) : ℝ :=
  𝔼 y, u y * s r d y

theorem conditioned (s : C → F → Y → ℝ) (u : Y → ℝ) (hu : ∀ y, |u y| ≤ 1) :
    (𝔼 r, (𝔼 d, vote s u r d)^2) ≤ cost s := by
  have h := TrialTrace.Cover.joint_bound (fun r y => 𝔼 d, s r d y) u hu
  dsimp only [TrialTrace.Cover.joint] at h
  simp only [expect_mul_expect] at h
  simp only [mul_expect] at h
  refine le_trans (le_of_eq ?_) h
  refine expect_congr rfl fun r _ => congrArg (· ^ 2) ?_
  exact expect_comm _ _ _

def overlap (f g : C → F → ℝ) : ℝ :=
  𝔼 r, 𝔼 d, f r d * g r d

def interaction (f g : C → F → ℝ) : ℝ :=
  (𝔼 r, 𝔼 d, 𝔼 e, (f r d - f r e) * (g r d - g r e)) / 2

variable [Nonempty F]

theorem centered (f g : C → F → ℝ) :
    overlap f g - interaction f g = 𝔼 r, (𝔼 d, f r d) * (𝔼 d, g r d) := by
  unfold overlap interaction
  rw [div_eq_mul_inv,expect_mul,← expect_sub_distrib]
  refine expect_congr rfl fun r _ => ?_
  simp only [sub_mul, mul_sub, expect_sub_distrib, Fintype.expect_const,
    ← mul_expect, ← expect_mul]
  ring

theorem covariance (s : C → F → Y → ℝ) (u : Y → ℝ) (hu : ∀ y, |u y| ≤ 1)
    (g : C → F → ℝ) :
    (overlap (vote s u) g - interaction (vote s u) g)^2 ≤
      cost s * 𝔼 r, (𝔼 d, g r d)^2 := by
  rw [centered]
  refine (expect_mul_sq_le_sq_mul_sq _ (fun r => 𝔼 d, vote s u r d)
    (fun r => 𝔼 d, g r d)).trans ?_
  exact mul_le_mul_of_nonneg_right (conditioned s u hu) (expect_nonneg fun _ _ => sq_nonneg _)

omit [Nonempty F] in
theorem row_weight (s : C → F → Y → ℝ) (u : Y → ℝ) (hu : ∀ y, |u y| ≤ 1)
    (g : C → ℝ) :
    (𝔼 r, (𝔼 d, vote s u r d) * g r)^2 ≤ cost s * 𝔼 r, (g r)^2 := by
  refine (expect_mul_sq_le_sq_mul_sq _ (fun r => 𝔼 d, vote s u r d) g).trans ?_
  exact mul_le_mul_of_nonneg_right (conditioned s u hu) (expect_nonneg fun _ _ => sq_nonneg _)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
