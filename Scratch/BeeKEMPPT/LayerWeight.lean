import Scratch.BeeKEMPPT.LayerArea

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal

variable {C F Y : Type} [Fintype C] [Fintype F] [Fintype Y]

/-- After the two copies have identical laws, a bounded multiplier not depending
    on the label can be discarded before the remaining single-cipher comparisons. -/
theorem strip (s : C → Y → ℝ) (w : C → ℝ) (hw : ∀ x, |w x| ≤ 1) :
    energy (fun r y => w r * s r y) ≤ energy s := by
  rw [transpose,transpose]
  refine expect_le_expect fun r _ => expect_le_expect fun t _ => ?_
  simp only [mul_mul_mul_comm (w r) _ (w t), ← mul_expect,mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← mul_pow, ← sq_abs]
  have h : |w r * w t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hw r) (hw t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)

theorem strip_before [Nonempty C] [Nonempty F] [Nonempty Y]
    (s : C → F → Y → ℝ) (w : C → F → ℝ) (hw : ∀ x d, |w x d| ≤ 1)
    {M : ℝ} (hs : ∀ r d y, |s r d y| ≤ M) :
    (cost (fun r d y => w r d * s r d y)) ^ 2 ≤
      M^2 * TrialTrace.Cover.joint (shared s) := by
  let t := fun r d y => w r d * s r d y
  exact (cost_sq t).trans ((monotone t).trans
    ((strip (shared s) (fun p => w p.1 p.2) (fun p => hw p.1 p.2)).trans
      (control (shared s) (M := M) fun p => hs p.1 p.2)))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.LayerSplit
end
