import Scratch.BeeKEMPPT.Research.matrix.ScalarPublic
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

def fairRun (b : Bool) (z : ℕ) : PMF Bool :=
  (BitString.uniformList (d z)).bind fun ω ↦
  (BitString.uniformList (S.pairs z).length).bind fun a ↦
  (BitString.uniformList (S.pairs z).length).bind fun f ↦
  (BitString.uniformList (S.pairs z).length).bind fun M ↦
  (BitString.uniformList (S.pairs z).length).bind fun Q ↦
  (BitString.uniformList (bits z)).bind fun k ↦
  (BitString.uniformList (S.coins z).length).bind fun t ↦
  (BitString.uniformList (bits z)).bind fun u ↦
    let old := p.program.pair (z,a)
    let root := p.program.pair (z,M)
    let tag := p.program.pair (z,Q)
    let c := p.program.encrypt (((z,root.2),k),t)
    let y := if b then p.program.share (z,root.1,tag.2) else u
    PMF.pure (Z (z,ω,pair old.1 old.2,(p.program.pair (z,f)).1,root.1,tag.1,c,y))

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] in
theorem fairRun_law (b : Bool) (z : ℕ) :
    cipher p (reader p Z d) b true z = fairRun p Z d b z := by
  rw [cipher_eq]
  simp only [JointRows.Bee.stage, gen, drawCipher, JointRows.trial, labels, reader,
    Crypto.MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, PMF.bind_const,
    left_pair, right_pair, fairRun]
  pmf_swap

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
