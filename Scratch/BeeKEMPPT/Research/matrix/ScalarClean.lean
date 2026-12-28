import Scratch.BeeKEMPPT.Research.matrix.ScalarFair
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open JointRows.Bee
open scoped NNReal BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (Z : Test → Bool) (d : ℕ → ℕ)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (time : Time Z) (len : ComputableInPolyTime d encUnary encUnary)
    (hk : HKR S W) (se : SingleCPA S W)

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] in
theorem advantage_replaced (z : ℕ) :
    Crypto.Game.advantage (cipher p (reader p Z d) true true z)
      (cipher p (reader p Z d) false true z) = ‖replaced S W Z d z‖₊ := by
  apply NNReal.eq
  rw [Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, Crypto.Game.coe_succProbability,
    fairRun_law, fairRun_law, arm_law, arm_law, arm_sub, coe_nnNorm, Real.norm_eq_abs]

include p time len hk se

theorem replaced_negligible : Crypto.Negligible (fun z ↦ ‖replaced S W Z d z‖₊) := by
  have small := public_negligible p Z d time len hk se
  simp_rw [advantage_replaced] at small
  exact small

theorem mean_iff : Crypto.Negligible (fun z ↦ ‖mean S W Z d z‖₊) ↔
    Crypto.Negligible (fun z ↦ ‖correlation S W Z d z‖₊) := by
  have err := replaced_negligible p Z d time len hk se
  constructor
  · intro ok
    refine Crypto.negligible_of_le (ok.add err) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    simp only [Pi.add_apply, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
    have h := abs_sub (mean S W Z d z) (replaced S W Z d z)
    rw [← mean_law, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith [abs_nonneg (correlation S W Z d z)]
  · intro ok
    refine Crypto.negligible_of_le ((ok.add ok).add err) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    simp only [Pi.add_apply, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
    have h := abs_add_le (2 * correlation S W Z d z) (replaced S W Z d z)
    rw [show 2 * correlation S W Z d z + replaced S W Z d z = mean S W Z d z by
      rw [mean_law, sub_add_cancel], abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
