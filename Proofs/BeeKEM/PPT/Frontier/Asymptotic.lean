module

public import Proofs.BeeKEM.Probability
public import CslibFrontier.Crypto.Game

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open scoped NNReal ENNReal

theorem negligible_iff (f : ℕ → ℝ≥0) :
    Cslib.Crypto.Negligible f ↔ Proofs.BeeKEM.Negligible (fun z ↦ (f z : ℝ≥0∞)) := by
  rw [Cslib.Crypto.negligible_iff]
  simp only [Proofs.BeeKEM.Negligible, ← ENNReal.coe_natCast, ← ENNReal.coe_pow,
    ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe]
  constructor
  · intro small k
    obtain ⟨m, hm⟩ := small k 1 zero_lt_one
    exact ⟨m, fun n hn ↦ (hm n hn).le⟩
  · intro small k δ hδ
    obtain ⟨m, hm⟩ := small (k + 1)
    obtain ⟨l, hl⟩ := exists_nat_gt δ⁻¹
    refine ⟨max m l, fun n hn ↦ ?_⟩
    obtain ⟨hmn, hln⟩ := max_le_iff.mp hn
    have large : δ⁻¹ < (n : ℝ≥0) := hl.trans_le (Nat.cast_le.mpr hln)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n : ℝ≥0) from zero_le)
    rw [← mul_assoc, ← pow_succ']
    exact (hm n hmn).trans_lt ((inv_lt_iff_one_lt_mul₀ hδ).mp large)

theorem game_iff (g : Bool → ℕ → PMF Bool) :
    Cslib.Crypto.Negligible (fun z ↦ Cslib.Crypto.Game.advantage (g true z) (g false z)) ↔
      Proofs.BeeKEM.Negligible (fun z ↦ ENNReal.ofReal
        |(g true z true).toReal - (g false z true).toReal|) := by
  rw [negligible_iff]
  apply iff_of_eq
  apply congrArg Proofs.BeeKEM.Negligible
  funext z
  rw [ENNReal.coe_nnreal_eq, Cslib.Crypto.Game.coe_advantage,
    Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.coe_succProbability]

theorem game_small {g : Bool → ℕ → PMF Bool}
    (h : Cslib.Crypto.Negligible (fun z ↦ Cslib.Crypto.Game.advantage (g true z) (g false z))) :
    Proofs.BeeKEM.Negligible (fun z ↦ ENNReal.ofReal
      |(g true z true).toReal - (g false z true).toReal|) :=
  (game_iff g).mp h

end Proofs.BeeKEM.Security.PPT
