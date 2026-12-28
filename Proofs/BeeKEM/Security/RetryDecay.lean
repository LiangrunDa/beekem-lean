module

public import Proofs.BeeKEM.Security.RetryPoint
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

theorem exponential : Negligible (fun z ↦ ENNReal.ofReal (1 / (2:ℝ)^(z+1))) := by
  intro n
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨b,fun z hz ↦ ?_⟩
  have h : (z : ℝ)^n / 2^z < 1 := hb z hz
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ z),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, ← mul_div_assoc, mul_one]
  refine le_trans ?_ h.le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

theorem small_delta {q : Nat → Nat} (pq : PolyBound q) :
    UniformSmall (fun z _ ↦ ENNReal.ofReal (delta (q z) (z+1))) := by
  have h : UniformSmall (fun z _ ↦ ENNReal.ofReal (1 / (2:ℝ)^(z+1))) :=
    ⟨_, exponential, fun _ _ _ ↦ le_rfl⟩
  refine (h.mul_poly (pq.add (PolyBound.const 1))).mono fun z _ _ ↦ ?_
  unfold delta
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc, mul_one]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
