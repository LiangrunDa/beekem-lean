import Scratch.BeeKEMPPT.Research.matrix.JointPrecision
import Scratch.BeeKEMPPT.Research.matrix.JointConcentration

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Rectangle (sign)
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 680000

variable {P : ℕ → Suite} {bits : ℕ → ℕ}
    {A H I : ℕ → Type} [∀ z, Nonempty (H z)] [∀ z, Fintype (I z)] [∀ z, Nonempty (I z)]
    (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (d n : ℕ → ℕ) [∀ z, NeZero (n z)]
    (G : ∀ z, Support (P z) (n z) (d z) (A z) (H z))
    (menu : ∀ z, Common (P z) (n z) (d z) → I z → H z × ℝ)

local notation "modelAt" z:arg => graph S d z (n z) (G z)
local notation "commonAt" z:arg => publicPart S d z (n z)
local notation "realAt" z:arg => inputs S d z (n z)

def mainTerm (z : ℕ) := (modelAt z).population (commonAt z)

theorem excess_bound (s : Bool)
    (real : ∀ z, RealWitness S W Z d z (n z) (G z) s)
    (cross : ∀ z, (G z).CrossWitness (S.key z) (draw S z) (drawCoin S z))
    (all : ∀ z, (modelAt z).Generalizes (commonAt z) (menu z))
    {B : ℕ → ℕ} (time : ComputableInPolyTime B encUnary encUnary)
    (size : ∀ z, Fintype.card (I z) ≤ 2^(B z))
    (train : ∀ (k : ℕ → ℕ) [∀ z, NeZero (k z)], ComputableInPolyTime k encUnary encUnary →
      ∃ fit : ∀ z, Common (P z) (n z) (d z) → (Fin (k z) → trainTape S z) → H z,
        (∀ z, (modelAt z).Optimal (fit z) (commonAt z)) ∧
        Crypto.Negligible (fun z ↦ ‖(modelAt z).lossL (fit z) (realAt z) (commonAt z)‖₊) ∧
        Crypto.Negligible (fun z ↦ ‖(modelAt z).lossR (fit z) (realAt z) (commonAt z)‖₊)) :
    Crypto.Negligible (excess (fun z ↦ sign s * mean S W Z d z) (mainTerm S d n G)) := by
  have ht : ComputableInPolyTime (fun z ↦ 32*(B z + 1)) encUnary encUnary :=
    unary_mul' (.const 32) (unary_add' time (.const 1))
  refine absorb ht _ _ fun k hk pos ↦ ?_
  let : ∀ z, NeZero (k z) := fun z ↦ ⟨(pos z).ne'⟩
  obtain ⟨fit,best,left,right⟩ := train k hk
  refine ⟨_,left.add right,fun z ↦ ?_⟩
  refine (scalar_bound S W Z d z (n z) (G z) (menu z) s (real z) (cross z)
    (all z) (k z) (fit z) (best z)).trans ?_
  simp only [mainTerm,Pi.add_apply,NNReal.coe_add,coe_nnNorm,Real.norm_eq_abs]
  rw [add_assoc _ ((modelAt z).lossL _ _ _) _]
  have bound := (modelAt z).complexity_bound (commonAt z) (menu z) (B z) (size z) (k z)
  exact add_le_add (add_le_add le_rfl bound) (add_le_add (le_abs_self _) (le_abs_self _))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
