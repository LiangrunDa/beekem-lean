module

public import Proofs.BeeKEM.PPT.Frontier.RecordAgreement

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Live Live.Wide Live.Wide.Select
open Lottery.Retry (mean mean_const)
open scoped ENNReal

theorem mean_bound {Q n : Nat} {ε : ℝ≥0∞} (pos : 0 < n)
    (f g : Fin n → Wide.Slot Q → ℝ)
    (ok : ∀ a i, ENNReal.ofReal |f a i - g a i| ≤ ε + ε) :
    ENNReal.ofReal |mean (fun a ↦ ∑ i, f a i) - mean (fun a ↦ ∑ i, g a i)| ≤
      ↑(Q+1) * (ε + ε) := by
  by_cases top : ε + ε = ⊤
  · rw [top, ENNReal.mul_top (by positivity)]
    exact le_top
  let d := (ε + ε).toReal
  have point (a : Fin n) (i : Wide.Slot Q) : |f a i - g a i| ≤ d :=
    (ENNReal.ofReal_le_iff_le_toReal top).mp (ok a i)
  have row (a : Fin n) : |(∑ i, f a i) - ∑ i, g a i| ≤ ((Q+1 : Nat) : ℝ) * d := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ ↦ point a i)).trans_eq ?_
    simp [Wide.Slot]
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mean, mean, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
  refine le_trans ?_ (mean_const pos (((Q+1 : Nat) : ℝ) * d)).le
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ ↦ row a)) (Nat.cast_nonneg n)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
