import Scratch.BeeKEMPPT.LayerLaw

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

variable {B C F Y : Type} [Fintype B] [Fintype C] [Fintype F] [Fintype Y]

def rest (actual s : B → C → F → Y → ℝ) (u : B → Y → ℝ)
    (v : B → C → F → ℝ) : ℝ :=
  mean (fun θ r d y => actual θ r d y - u θ y * s θ r d y * v θ r d) +
  𝔼 θ, interaction (vote (s θ) (u θ)) (v θ)

theorem remove (f s : B → C → F → Y → ℝ) (u : B → Y → ℝ) (v : B → C → F → ℝ) :
    mean f - rest f s u v =
      𝔼 θ, (overlap (vote (s θ) (u θ)) (v θ) - interaction (vote (s θ) (u θ)) (v θ)) := by
  simp only [rest, mean, expect_sub_distrib, overlap, vote, expect_mul]
  ring

theorem subtract [Nonempty F] (f s : B → C → F → Y → ℝ)
    (u : B → Y → ℝ) (hu : ∀ θ y, |u θ y| ≤ 1) (v : B → C → F → ℝ) :
    (mean f - rest f s u v)^2 ≤
      (𝔼 θ, cost (s θ)) * (𝔼 θ, 𝔼 r, (𝔼 d, v θ r d)^2) := by
  rw [remove]
  simp_rw [centered]
  let h : B × C → ℝ := fun a => 𝔼 d, vote (s a.1) (u a.1) a.2 d
  let j : B × C → ℝ := fun a => 𝔼 d, v a.1 a.2 d
  have cs := expect_mul_sq_le_sq_mul_sq univ h j
  rw [uniform_product, uniform_product, uniform_product] at cs
  refine cs.trans ?_
  exact mul_le_mul_of_nonneg_right (expect_le_expect fun θ _ => conditioned (s θ) (u θ) (hu θ))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
