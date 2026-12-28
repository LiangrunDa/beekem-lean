module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Live Live.Wide Live.Wide.Select
open scoped ENNReal

private theorem ratio_accuracy (a b : Nat) :
    Accuracy a (fun z _ ↦ ENNReal.ofReal (((z : ℝ)+1)^b / (((z : ℝ)+1)^(a+b)+1))) := by
  refine ⟨0,fun z _ _ _ ↦ ?_⟩
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul,pow_add]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)

theorem converge {q : Nat → Nat} {x y : Residual.Amount} (pq : PolyBound q)
    (ok : ∀ a : Nat, ∃ b : Nat, ∃ u : Residual.Amount, Residual.Close x u ∧
      ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k →
        ENNReal.ofReal |u z k - y z k| ≤ (↑(q z + 1 : Nat) : ℝ≥0∞) *
          (ENNReal.ofReal (((z : ℝ)+1)^b / (((z : ℝ)+1)^(a+b)+1)) +
            ENNReal.ofReal (((z : ℝ)+1)^b / (((z : ℝ)+1)^(a+b)+1)))) :
    Residual.Close x y := by
  obtain ⟨c,n,poly⟩ := pq.add (PolyBound.const 1)
  refine UniformSmall.iff_accuracy.mpr fun d ↦ ?_
  obtain ⟨b,u,near,est⟩ := ok (d+1+c+1)
  apply Levels.Family.accurate_close near
  have one := ratio_accuracy (d+1+c+1) b
  obtain ⟨N,hN⟩ := (one.add one).scale (d := d+1) (a := c) (f := fun z ↦ q z + 1) poly
  obtain ⟨l,hl⟩ := Filter.eventually_atTop.mp est
  refine ⟨max N l,fun z hz k hk ↦ ?_⟩
  obtain ⟨large,late⟩ := max_le_iff.mp hz
  exact (mul_le_mul_right (hl z late k hk) _).trans (hN z large k hk)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
