module

public import Proofs.BeeKEM.Security.SelectLevelsSharedJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Sharing

open Attention (Law mass eligible serves noEdit)
open SharedRows (Template Accepts)

noncomputable def slack (z : Nat) : ℝ≥0∞ := (((z+1 : Nat) : ℝ≥0∞)^z)⁻¹

noncomputable def threshold (z : Nat) (u : ℝ≥0∞) : ℝ≥0∞ := u ^ (((2 : Nat) : ℝ)⁻¹) + slack z

theorem slack_small : UniformSmall (fun z _ ↦ slack z) := by
  apply UniformSmall.iff_accuracy.mpr
  intro d
  refine ⟨d,fun z hz _ _ ↦ ?_⟩
  have one : (1 : ℝ≥0∞) ≤ (↑(z+1 : Nat) : ℝ≥0∞) := Nat.one_le_cast.mpr (by omega)
  have le : (z : ℝ≥0∞) ^ d ≤ ((z+1 : Nat) : ℝ≥0∞) ^ z :=
    (pow_le_pow_left (Nat.cast_le.mpr (Nat.le_succ z)) d).trans (pow_le_pow_right₀ one hz)
  exact (mul_le_mul' le le_rfl).trans (ENNReal.mul_inv_le_one _)

theorem threshold_small {v : Nat → Nat → ℝ≥0∞} (small : UniformSmall v) :
    UniformSmall (fun z k ↦ threshold z (v z k)) := by
  refine UniformSmall.add (small_of_square small fun z k _ ↦ ?_) slack_small
  exact (ENNReal.rpow_inv_natCast_pow (by decide : 2 ≠ 0) (v z k)).le

theorem tiny (z : Nat) {u : ℝ≥0∞} (cap : u ≤ 4) : u < (threshold z u)^2 := by
  have fin : u ≠ ⊤ := (cap.trans_lt (by norm_num)).ne
  have pos : slack z ≠ 0 := ENNReal.inv_ne_zero.mpr
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  exact (ENNReal.rpow_inv_natCast_pow (by decide : 2 ≠ 0) u).symm.trans_lt
    (ENNReal.pow_lt_pow_left (by decide)
      (ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg (by positivity) fin) pos))

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound fun z ↦ SharedRows.width (m z) (q z) :=
  let v := pq.add (PolyBound.const 1)
  (v.mul (PolyBound.const 2)).add ((pm.add (PolyBound.const 1)).add v)

end Sharing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
