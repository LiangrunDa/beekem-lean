import Scratch.BeeKEMPPT.CrossLaw
import Scratch.BeeKEMPPT.LabelBound

noncomputable section
namespace JointRows.Bee.CrossView

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
open PairKernel Finset

private theorem finite_bind {A B : Type} {p : PMF A} (h : p.support.Finite)
    {f : A → PMF B} (hf : ∀ x, (f x).support.Finite) : (p.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact h.biUnion (fun x _ ↦ hf x)

private theorem finite_coins (n : ℕ) : (BitString.uniformList n).support.Finite := by
  rw [BitString.uniformList,PMF.support_map]
  exact Set.Finite.image _ (Set.toFinite _)

theorem finite4 (z : ℕ) : (rows4 p z).support.Finite := by
  simp only [rows4,gen,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
    PMF.bind_bind,PMF.pure_bind]
  refine finite_bind (finite_coins _) fun _ ↦ finite_bind (finite_coins _) fun _ ↦
    finite_bind (finite_coins _) fun _ ↦ finite_bind (finite_coins _) fun _ ↦ ?_
  rw [PMF.support_pure]
  exact Set.finite_singleton _

def old (x : Detail) : Row := (x.1,x.2.1.1,x.2.2.1.1,x.2.2.2)
def held (z : ℕ) (x : Detail) : W :=
  pair x.2.2.1.1 (pair (pair x.1.1 x.2.1.1) (full z (old x)))

def restore (d : Reader) : Reader := fun t ↦ d ((t.1.1,right (right t.1.2)),left t.2)

theorem restored (d : Reader) (b : Bool) (z : ℕ) :
    rate (rows4 p) held (reveal p) (restore d) b z = rate (rows p) full (labels p) d b z := by
  simp only [rate,rows4,held,reveal,restore,trial,rows,labels,old,full,
    ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind,left_pair,right_pair]

def edge (z : ℕ) (x : Detail) (g : W → ℝ) :=
  act (reveal p) (ready4 p) (z,visible p z x) g

def response (d : Reader) (z : ℕ) (x : Detail) (y : W) := Kernel.out d z (old x) (left y)

theorem same (d : Reader) (z : ℕ) (x : Detail) :
    bias (reveal p) (restore d) (z,held z x) = edge p z x (response d z x) := by
  let e : Reader := fun t ↦ d ((t.1.1,full z (old x)),left t.2)
  have eq : bias (reveal p) (restore d) (z,held z x) =
      bias (reveal p) e (z,visible p z x) := by
    simp only [bias,trial,reveal,restore,held,visible,left_pair,right_pair,e]
  rw [eq,linear _ (ready4 p)]
  rfl

def residual (d : Reader) (z : ℕ) (g : Detail → W → ℝ) :=
  mean (rows4 p) (finite4 p) z fun x ↦ edge p z x (fun y ↦ response d z x y - g x y)

theorem remove (d : Reader) (z : ℕ) (g : Detail → W → ℝ) :
    Kernel.realDiff p d z - residual p d z g =
      mean (rows4 p) (finite4 p) z (fun x ↦ edge p z x (g x)) := by
  rw [Kernel.realDiff,← restored,← restored,← mean_signed _ _ _ (finite4 p)]
  unfold residual mean
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [same,← mul_sub]
  simp only [edge,act,mul_sub,sum_sub_distrib,sub_sub_cancel]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem bound (hk : HKR S w) (se : SingleCPA S w) (k : Probe) (hkf : Timely k)
    {T : ℕ → ℕ} (ht : PolynomiallyBounded T) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ (d : Reader) (z : ℕ) (J : Type) [Fintype J] (φ : Detail → J → W → ℝ) (c : Detail → J → ℝ),
        (∀ x ∈ (rows4 p z).support,
          Represents (reveal p) k (ready4 p) (z,visible p z x) (φ x)) →
        mean (rows4 p) (finite4 p) z (fun x ↦ ∑ i, c x i ^ 2) ≤ T z →
        |Kernel.realDiff p d z - residual p d z (fun x y ↦ ∑ i, c x i * φ x i y)| ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,control⟩ := PairKernel.uniform (reveal p) k (ready4 p) (rows4 p)
    (visible p) (finite4 p) hkf (secure p hk se) ht
  refine ⟨_,hδ.sqrt,?_⟩
  intro d z J _ φ c rep cost
  rw [remove]
  let f := fun x ↦ edge p z x (fun y ↦ ∑ i, c x i * φ x i y)
  have mono : |mean (rows4 p) (finite4 p) z f| ≤
      mean (rows4 p) (finite4 p) z (fun x ↦ |f x|) := by
    unfold mean
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,le_refl]
  refine mono.trans ?_
  let t : ℝ≥0 := ⟨mean (rows4 p) (finite4 p) z (fun x ↦ |f x|),
    sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)⟩
  change (t : ℝ) ≤ ((δ z).sqrt : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [NNReal.le_sqrt_iff_sq_le]
  exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_pow]; exact control z J φ c rep cost)

end JointRows.Bee.CrossView
