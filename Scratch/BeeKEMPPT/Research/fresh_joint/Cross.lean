module

public import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace JointRows.Corners

open scoped BigOperators RealInnerProductSpace

variable {A X Q : Type} [Fintype A] [Fintype X] [Fintype Q]

def cross (f g h k : A → X → Q → ℝ) :=
  𝔼 a, 𝔼 x, 𝔼 q, 𝔼 r, 𝔼 y, g a x r * (h a y q * (k a y r * f a x q))

theorem pull {Z : Type} [Fintype Z] (f : A → X → Q → Z → ℝ) :
    (𝔼 a, 𝔼 x, 𝔼 q, 𝔼 z, f a x q z) = 𝔼 z, 𝔼 a, 𝔼 x, 𝔼 q, f a x q z := by
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_comm _ _ _

theorem cross_eq (f g h k : A → X → Q → ℝ) :
    cross f g h k =
      𝔼 r, 𝔼 y, weighted f (fun a x ↦ g a x r) (fun a q ↦ h a y q * k a y r) := by
  unfold cross
  rw [pull]
  refine Finset.expect_congr rfl fun r _ ↦ ?_
  rw [pull]
  refine Finset.expect_congr rfl fun y _ ↦ Finset.expect_congr rfl fun a _ ↦ ?_
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun q _ ↦ ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

theorem cross_sub (f g : A → X → Q → ℝ) :
    box f - cross (f - g) f f f = cross g f f f := by
  rw [box_expand,cross,cross]
  simp only [Pi.sub_apply,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
  refine Finset.expect_congr rfl fun q _ ↦ Finset.expect_congr rfl fun r _ ↦ ?_
  exact Finset.expect_congr rfl fun _ _ ↦ by ring

end JointRows.Corners

namespace JointRows.Bee.Rect

open Cslib Cslib.Crypto JointRows.Corners
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped NNReal BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (d g : Reader) (z : ℕ)

abbrev Data (S : Setup P bits) (z : ℕ) := Seed S z → Branch S z → Seed S z → ℝ

def UnitData (f : Data S z) := ∀ a x q, |f a x q| ≤ 1

theorem edge_unit (priv : Bool) : UnitData z (edge p priv d z) := by
  intro a x q
  unfold edge
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro u _
  have h (v : W) : 0 ≤ response p priv d z a x q v ∧ response p priv d z a x q v ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])⟩
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (h _).1).trans (h _).2, (sub_le_self _ (h _).1).trans (h _).2⟩

theorem mixed_bound (f h k : Data S z) (hf : UnitData z f) (hh : UnitData z h)
    (hk : UnitData z k) :
    |cross (edge p false g z) f h k| ≤
      (NNReal.sqrt (NNReal.sqrt (fourth p false g z)) : ℝ) := by
  rw [cross_eq]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun r _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
  refine weighted_le _ _ _ _ _ _ (fun a x ↦ ?_) (fun a q ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact hf a x r
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh a y q)).trans (hk a y r)

def residual (z : ℕ) : ℝ :=
  let f := edge p true d z
  cross (f - edge p false g z) f f f

theorem compare :
    |(fourth p true d z : ℝ) - residual p d g z| ≤
      (NNReal.sqrt (NNReal.sqrt (fourth p false g z)) : ℝ) := by
  change |box (edge p true d z) - cross _ _ _ _| ≤ _
  rw [cross_sub]
  exact mixed_bound p g z _ _ _ (edge_unit p d z true) (edge_unit p d z true)
    (edge_unit p d z true)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem public_corner (hk : HKR S w) (se : SingleCPA S w) (hg : Fast g) :
    ∃ ε, Negligible ε ∧ ∀ (z : ℕ) (f h k : Data S z),
      UnitData z f → UnitData z h → UnitData z k →
        |cross (edge p false g z) f h k| ≤ (ε z : ℝ) :=
  ⟨_,(public_fourth p g hk se hg).sqrt.sqrt,mixed_bound p g⟩

theorem scalar_residual (hk : HKR S w) (se : SingleCPA S w) (hg : Fast g) :
    Secure (rows p) full (labels p) ↔
      ∀ d, Fast d → Negligible (fun z ↦ Real.toNNReal |residual p d g z|) := by
  rw [scalar_fourth]
  have hn := (public_fourth p g hk se hg).sqrt.sqrt
  constructor
  · intro h d hd
    refine negligible_of_le ((h d hd).add hn) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (abs_nonneg _), Pi.add_apply,NNReal.coe_add]
    obtain ⟨lo,up⟩ := abs_le.mp (compare p d g z)
    have nonneg : 0 ≤ (fourth p true d z : ℝ) := by positivity
    exact abs_le.mpr (by constructor <;> linarith only [lo,up,nonneg])
  · intro h d hd
    refine negligible_of_le ((h d hd).add hn) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply,NNReal.coe_add,Real.coe_toNNReal _ (abs_nonneg _)]
    linarith [(abs_le.mp (compare p d g z)).2,le_abs_self (residual p d g z)]

end JointRows.Bee.Rect

#print axioms JointRows.Bee.Rect.public_corner
#print axioms JointRows.Bee.Rect.scalar_residual
