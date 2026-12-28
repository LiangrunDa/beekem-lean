import Scratch.BeeKEMPPT.PairKernel
import Scratch.BeeKEMPPT.Research.moments.ScalarRate

noncomputable section
namespace JointRows.Bee.Kernel

open Cslib Cslib.Probability Cslib.Crypto
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Proofs.BeeKEM.Security.ScalarTransfer.Product
open PairKernel Finset
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def direction (z : ℕ) (x : Row) (f : W → ℝ) : ℝ :=
  act (labels p) (ready p) (z,seen z x) f

def out (d : Reader) (z : ℕ) (x : Row) (y : W) :=
  (ProbComp.eval (d ((z,full z x),y)) true).toReal

theorem unchanged (d : Reader) (z : ℕ) (x : Row) :
    bias (labels p) d (z,full z x) = direction p z x (out d z x) := by
  let e : Reader := fun t ↦ d ((t.1.1,full z x),t.2)
  have h : bias (labels p) d (z,full z x) = bias (labels p) e (z,seen z x) := by
    simp only [bias,trial,labels,e,full,seen,Fields.left_pair]
  rw [h,linear _ (ready p)]
  rfl

def realDiff (d : Reader) (z : ℕ) : ℝ :=
  (rate (rows p) full (labels p) d true z true).toReal -
    (rate (rows p) full (labels p) d false z true).toReal

def residue (d : Reader) (z : ℕ) (f : Row → W → ℝ) :=
  mean (rows p) (finite_rows p) z fun x ↦ direction p z x (fun y ↦ out d z x y - f x y)

theorem remove (d : Reader) (z : ℕ) (f : Row → W → ℝ) :
    realDiff p d z - residue p d z f =
      mean (rows p) (finite_rows p) z (fun x ↦ direction p z x (f x)) := by
  rw [realDiff,← mean_signed _ _ _ (finite_rows p)]
  unfold residue mean
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [unchanged,← mul_sub]
  simp only [direction, act, mul_sub, sum_sub_distrib, sub_sub_cancel]

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

/-- The bound uses the honest ciphertext and full private field of the very same row.
The part left after subtraction retains its sign. -/
theorem signed_remainder (hk : HKR S w) (se : SingleCPA S w) (k : Probe) (hkf : Timely k)
    {T : ℕ → ℕ} (ht : PolynomiallyBounded T) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ (d : Reader) (z : ℕ) (J : Type) [Fintype J] (φ : Row → J → W → ℝ) (c : Row → J → ℝ),
        (∀ x ∈ (rows p z).support,
          Represents (labels p) k (ready p) (z,seen z x) (φ x)) →
        mean (rows p) (finite_rows p) z (fun x ↦ ∑ i, c x i ^ 2) ≤ T z →
        |realDiff p d z - residue p d z (fun x y ↦ ∑ i, c x i * φ x i y)| ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,control⟩ := PairKernel.uniform (labels p) k (ready p) (rows p)
    seen (finite_rows p) hkf (public_secure p hk se) ht
  refine ⟨_,hδ.sqrt,?_⟩
  intro d z J _ φ c rep cost
  rw [remove]
  let f := fun x ↦ direction p z x (fun y ↦ ∑ i, c x i * φ x i y)
  have mono : |mean (rows p) (finite_rows p) z f| ≤
      mean (rows p) (finite_rows p) z (fun x ↦ |f x|) := by
    unfold mean
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,le_refl]
  refine mono.trans ?_
  let t : ℝ≥0 := ⟨mean (rows p) (finite_rows p) z (fun x ↦ |f x|),
    sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)⟩
  change (t : ℝ) ≤ ((δ z).sqrt : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [NNReal.le_sqrt_iff_sq_le]
  exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_pow]; exact control z J φ c rep cost)

end JointRows.Bee.Kernel
