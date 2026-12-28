import Scratch.BeeKEMPPT.PadExperiment
import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (left right left_pair right_pair)
open JointRows.Bee Finset
open scoped NNReal BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool) (u : ℕ → ℕ)

def apartReader (bits : ℕ → ℕ) (T : Test → Bool) (u : ℕ → ℕ) : JointRows.Reader :=
  fun x ↦ do
    let ω ← BitString.sampleList (u x.1.1)
    let j ← BitString.sampleList (bits x.1.1)
    return T (x.1.1, ω, j, left x.1.2, left x.2, right (right x.1.2), right x.2)

theorem apartReader_fast (ht : Time T) (hu : ComputableInPolyTime u encUnary encUnary)
    (hb : ComputableInPolyTime bits encUnary encUnary) :
    JointRows.Fast (apartReader bits T u) := by
  unfold Time code at ht
  unfold JointRows.Fast
  realize_ppt [apartReader]

def apartRun (b : Bool) (z : ℕ) : PMF Bool :=
  (BitString.uniformList (u z)).bind fun ω ↦
  (BitString.uniformList (bits z)).bind fun k ↦
  (BitString.uniformList (bits z)).bind fun j ↦
  (BitString.uniformList (S.pairs z).length).bind fun x ↦
  (BitString.uniformList (S.pairs z).length).bind fun y ↦
  (BitString.uniformList (S.coins z).length).bind fun t ↦
  (BitString.uniformList (bits z)).bind fun v ↦
    let root := p.program.pair (z,x)
    let tag := p.program.pair (z,y)
    let c := p.program.encrypt (((z,root.2),k),t)
    let h := if b then p.program.share (z,root.1,tag.2) else v
    PMF.pure (T (z,ω,j,root.1,tag.1,c,h))

private theorem pure_bit (x : Bool) : (PMF.pure x true).toReal = if x then 1 else 0 := by
  cases x <;> simp [PMF.pure_apply]

def apartArm (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ)
    (b : Bool) (z : ℕ) : ℝ :=
  let pair := fun t ↦ ((S.pairs z).run t).value
  𝔼 ω : Bits (u z), 𝔼 k, 𝔼 j, 𝔼 x, 𝔼 y, 𝔼 t, 𝔼 v,
    let c := (P z).enc ((S.key z).symm k) (pair x).2 ((S.coins z).run t).value
    let h := if b then (P z).share (pair y).1 (pair x).2 else (S.key z).symm v
    observe S W T z (List.ofFn ω) ((S.key z).symm j) (pair x).1 (pair y).1 c h

theorem apartArm_sub (z : ℕ) :
    apartArm S W T u true z - apartArm S W T u false z = apart S W T u z := by
  simp only [apart, atKeys, value, apartArm, Bool.false_eq_true, ↓reduceIte,
    Fintype.expect_const, expect_sub_distrib]

private theorem root_match (z : ℕ) (x y : Bits (S.pairs z).length) :
    (P z).share ((S.pairs z).run x).value.1 ((S.pairs z).run y).value.2 =
    (P z).share ((S.pairs z).run y).value.1 ((S.pairs z).run x).value.2 := by
  rw [← S.pointwise z y, ← S.pointwise z x]
  exact (S.K z).symmetry _ _

theorem apartArm_law (b : Bool) (z : ℕ) :
    (apartRun p T u b z true).toReal = apartArm S W T u b z := by
  simp only [apartRun, Rect.eval_tape, pure_bit, apartArm]
  refine expect_congr rfl fun ω _ ↦ expect_congr rfl fun k _ ↦ expect_congr rfl fun j _ ↦ ?_
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
  refine expect_congr rfl fun t _ ↦ expect_congr rfl fun v _ ↦ ?_
  cases b <;> simp only [p.good.keys z, p.good.encrypt z, p.good.share z, observe,
    Setup.enc, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
  rw [root_match z x y]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem independent_cipher_negligible (hk : HKR S W) (se : SingleCPA S W)
    (d : JointRows.Reader) (hd : JointRows.Fast d) :
    Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (cipher p d true true z) (cipher p d false true z)) := by
  have side (b : Bool) : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (cipher p d b true z) (cipher p d b false z)) :=
    se JointRows.W encBits _ (stage_fast p d b hd)
  have middle : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (read (S := S) (w := W) true (last p d) z)
      (read (S := S) (w := W) false (last p d) z)) :=
    hk _ (last_fast p d hd)
  simp_rw [last_cipher] at middle
  refine Crypto.negligible_of_le ((side true).add (middle.add (side false))) fun z ↦ ?_
  apply le_trans (Crypto.Game.advantage_triangle _ (cipher p d true false z) _)
  apply add_le_add le_rfl
  apply le_trans (Crypto.Game.advantage_triangle _ (cipher p d false false z) _)
  exact add_le_add le_rfl (Crypto.Game.advantage_comm _ _).le

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] in
theorem apartRun_law (b : Bool) (z : ℕ) :
    cipher p (apartReader bits T u) b true z = apartRun p T u b z := by
  rw [cipher_eq]
  simp only [JointRows.Bee.stage, gen, drawCipher, JointRows.trial, labels, apartReader,
    Crypto.MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, PMF.bind_const,
    left_pair, right_pair, apartRun]
  pmf_swap

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] in
theorem apart_advantage (z : ℕ) :
    Crypto.Game.advantage (cipher p (apartReader bits T u) true true z)
      (cipher p (apartReader bits T u) false true z) = ‖apart S W T u z‖₊ := by
  apply NNReal.eq
  rw [Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, Crypto.Game.coe_succProbability,
    apartRun_law, apartRun_law, apartArm_law, apartArm_law, apartArm_sub,
    coe_nnNorm, Real.norm_eq_abs]

include p in

theorem apart_negligible (hk : HKR S W) (se : SingleCPA S W)
    (ht : Time T) (hu : ComputableInPolyTime u encUnary encUnary) :
    Crypto.Negligible (fun z ↦ ‖apart S W T u z‖₊) := by
  have h := independent_cipher_negligible p hk se _
    (apartReader_fast T u ht hu p.size.secret)
  simp_rw [apart_advantage] at h
  exact h

#print axioms independent_cipher_negligible
#print axioms apart_advantage
#print axioms apart_negligible

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
