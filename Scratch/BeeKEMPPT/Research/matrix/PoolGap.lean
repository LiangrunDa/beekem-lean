import Scratch.BeeKEMPPT.Research.matrix.PoolRank

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {P : Operator I J}

structure Projection (P : Operator I J) : Prop where
  supp : Supported P
  sq : P * P = P
  sym : Pᵀ = P

theorem gap_point (hm : 2 ≤ Fintype.card J) (h : Projection P) (π : Draw I J) :
    energy P (B π) - (capacity I J - P.rank) / ((Fintype.card J : ℝ)-1) =
      -(B π ⬝ᵥ (P *ᵥ B π) - P.trace / ((Fintype.card J : ℝ)-1)) := by
  rw [energy_eq h.supp h.sq h.sym,full hm,rank_trace h.sq,sub_div]
  ring

variable [Fintype Ω] (π : Ω → Draw I J) (g : Ω → ℝ)
    (Q : Ω → Operator I J) (e : Operator I J)

def allowance (e : Operator I J) := ∑ a, ∑ b, 2*e a b

theorem rank_gap (hm : 2 ≤ Fintype.card J) (hp : ∀ w, Projection (Q w))
    (hc : Calibrated π g Q e) (he : ∀ a b, 0 ≤ e a b) :
    |(𝔼 w, g w * energy (Q w) (B (π w))) -
      (𝔼 w, g w * (capacity I J - (Q w).rank)) / ((Fintype.card J : ℝ)-1)| ≤ allowance e := by
  have eq (w : Ω) :
      g w * energy (Q w) (B (π w)) - g w * (capacity I J - (Q w).rank) / ((Fintype.card J : ℝ)-1)
        = -(g w * (B (π w) ⬝ᵥ (Q w *ᵥ B (π w)) -
          (Q w).trace / ((Fintype.card J : ℝ)-1))) := by
    rw [mul_div_assoc,← mul_sub,gap_point hm (hp w),mul_neg]
  rw [expect_div, ← expect_sub_distrib]
  simp only [eq, expect_neg_distrib, abs_neg]
  exact weighted π g Q e hm (fun w ↦ (hp w).supp) hc he

theorem rank_gap_le (hm : 2 ≤ Fintype.card J) (hp : ∀ w, Projection (Q w))
    (hc : Calibrated π g Q e) (he : ∀ a b, 0 ≤ e a b) :
    (𝔼 w, g w * (capacity I J - (Q w).rank)) ≤ ((Fintype.card J : ℝ)-1) *
      ((𝔼 w, g w * energy (Q w) (B (π w))) + allowance e) := by
  have h : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hm
  rw [← div_le_iff₀' (by linarith : 0 < (Fintype.card J : ℝ)-1)]
  linarith [(abs_le.mp (rank_gap π g Q e hm hp hc he)).1]

end Proofs.BeeKEM.Security.Pool
