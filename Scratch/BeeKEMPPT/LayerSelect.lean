import Scratch.BeeKEMPPT.LayerFeature

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

namespace Feature
variable {Ω C F I Y : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype C] [Fintype F] [Nonempty F] [Fintype I] [Fintype Y] [Nonempty Y]

theorem merged (s : C → F → Y → ℝ) (a : C × F → I → ℝ) (v : C × F → I → Y → ℝ)
    (eq : shared s = read a v) {M : ℝ} (hb : ∀ r d y, |s r d y| ≤ M) :
    cost s ^ 4 ≤ (M^2)^2 * Mass.power (fun _ _ => 1) v * mass a ^ 2 := by
  have h := (cost_sq s).trans (monotone s)
  rw [eq] at h
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, mul_comm _ (mass a ^ 2)]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (estimate a v ?_)
  rw [← eq]
  exact fun x => hb x.1 x.2

theorem terminal (s : Ω → C → F → Y → ℝ)
    (a : Ω → C × F → I → ℝ) (v : Ω → C × F → I → Y → ℝ)
    (eq : ∀ q, shared (s q) = read (a q) (v q))
    {M : ℝ} (hb : ∀ q r d y, |s q r d y| ≤ M) :
    (𝔼 q, cost (s q)) ^ 4 ≤
      (M^2)^2 * (𝔼 q, Mass.power (fun _ _ => 1) (v q)) * (𝔼 q, mass (a q)) ^ 2 := by
  rw [mul_expect]
  refine Mass.fourth _ _ _ ?_ ?_ ?_ (fun q => merged (s q) (a q) (v q) (eq q) (hb q))
  · exact fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _
  · exact fun _ => mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _)
  · exact fun _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end Feature

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
