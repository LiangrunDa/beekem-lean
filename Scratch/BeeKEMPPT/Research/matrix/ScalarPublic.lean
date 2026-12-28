import Scratch.BeeKEMPPT.Research.matrix.ScalarRectangle
import Scratch.BeeKEMPPT.Research.fresh_joint.Conditional

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open JointRows.Bee
open scoped NNReal BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (Z : Test → Bool) (d : ℕ → ℕ)

def reader : JointRows.Reader := fun x ↦ do
  let ω ← BitString.sampleList (d x.1.1)
  let a ← gen p x.1.1
  let v := x.1.2
  return Z (x.1.1,ω,pair a.1 a.2,right (left (right v)),left v,left x.2,
    right (right v),right x.2)

theorem reader_fast (time : Time Z) (len : ComputableInPolyTime d encUnary encUnary) :
    JointRows.Fast (reader p Z d) := by
  have hg := p.good.time.pair
  have hp := p.size.pairs
  unfold Time code at time
  unfold JointRows.Fast
  realize_ppt [reader,gen]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem public_negligible (time : Time Z) (len : ComputableInPolyTime d encUnary encUnary)
    (hk : HKR S W) (se : SingleCPA S W) :
    Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (cipher p (reader p Z d) true true z) (cipher p (reader p Z d) false true z)) := by
  have ht := reader_fast p Z d time len
  have side (b : Bool) : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (cipher p (reader p Z d) b true z) (cipher p (reader p Z d) b false z)) :=
    se JointRows.W encBits _ (stage_fast p _ b ht)
  have mid : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (read (S := S) (w := W) true (last p (reader p Z d)) z)
      (read (S := S) (w := W) false (last p (reader p Z d)) z)) :=
    hk _ (last_fast p _ ht)
  simp_rw [last_cipher] at mid
  refine Crypto.negligible_of_le ((side true).add (mid.add (side false))) fun z ↦ ?_
  apply le_trans (Crypto.Game.advantage_triangle _ (cipher p (reader p Z d) true false z) _)
  apply add_le_add le_rfl
  apply le_trans (Crypto.Game.advantage_triangle _ (cipher p (reader p Z d) false false z) _)
  exact add_le_add le_rfl (Crypto.Game.advantage_comm _ _).le

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
