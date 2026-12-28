import Scratch.BeeKEMPPT.Research.matrix.ScalarCoins
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open JointRows.Bee
open scoped NNReal BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (Z : Test → Bool) (d : ℕ → ℕ)
open MeasureTheory Finset

theorem uniform_mean {X : Type} (n : ℕ) (f : Word → PMF X) (out : X) :
    ((BitString.uniformList n).bind f out).toReal =
      𝔼 t : Bits n, (f (List.ofFn t) out).toReal := by
  rw [← toss_eq, PPT.toss, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    Fintype.expect_eq_sum_div_card, IdealSecret.card]
  simp only [Measure.toPMF_apply, ENNReal.toReal_mul, uniform_singleton, ← mul_sum,
    div_eq_inv_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, Function.comp_apply]

theorem pure_bit (x : Bool) : (PMF.pure x true).toReal = if x then 1 else 0 := by
  cases x <;> simp [PMF.pure_apply]

def arm (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (d : ℕ → ℕ) (b : Bool) (z : ℕ) : ℝ :=
  let gen := fun t ↦ ((S.pairs z).run t).value
  𝔼 ω : Bits (d z), 𝔼 a, 𝔼 f, 𝔼 M, 𝔼 Q, 𝔼 k, 𝔼 t, 𝔼 u,
    let c := (P z).enc ((S.key z).symm k) (gen M).2 ((S.coins z).run t).value
    let y := if b then (P z).share (gen Q).1 (gen M).2 else (S.key z).symm u
    observe S W Z z (List.ofFn ω) (gen a) (gen f).1 (gen M).1 (gen Q).1 c y

theorem arm_sub (z : ℕ) : arm S W Z d true z - arm S W Z d false z = replaced S W Z d z := by
  simp only [replaced, fair, independent, arm, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const,
    expect_sub_distrib]

theorem root_match (z : ℕ) (x y : Bits (S.pairs z).length) :
    (P z).share ((S.pairs z).run x).value.1 ((S.pairs z).run y).value.2 =
    (P z).share ((S.pairs z).run y).value.1 ((S.pairs z).run x).value.2 := by
  rw [← S.pointwise z y, ← S.pointwise z x]
  exact (S.K z).symmetry _ _

theorem arm_law (b : Bool) (z : ℕ) : (fairRun p Z d b z true).toReal = arm S W Z d b z := by
  simp only [fairRun, uniform_mean, pure_bit, arm]
  refine expect_congr rfl fun ω _ ↦ expect_congr rfl fun a _ ↦ expect_congr rfl fun f _ ↦ ?_
  refine expect_congr rfl fun M _ ↦ expect_congr rfl fun Q _ ↦ expect_congr rfl fun k _ ↦ ?_
  refine expect_congr rfl fun t _ ↦ expect_congr rfl fun u _ ↦ ?_
  cases b <;> simp only [p.good.keys z, p.good.encrypt z, p.good.share z, observe, Fields.pairCode,
    Setup.enc, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
  rw [root_match z M Q]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle
