import Scratch.BeeKEMPPT.LabelDensity

noncomputable section
namespace JointRows.Bee.Hidden

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open PairKernel Finset
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

def loss (z : ℕ) (x : Row) (g : W → ℝ) :=
  ∑' y, (law (labels p) (z,seen z x) false y).toReal *
    |Kernel.out (readFull p) z x y - g y|

theorem out_bit (z : ℕ) (x : Row) (y : W) :
    Kernel.out (readFull p) z x y = if matchBit p z x.1.2 y then 1 else 0 := by
  simp only [Kernel.out,readFull,full,left_pair,right_pair,ProbComp.eval_pure,PMF.pure_apply]
  cases matchBit p z x.1.2 y <;> simp

private theorem bit_loss (b : Bool) (s t g : ℝ) (hs : 0 ≤ s)
    (ht : t = (if b then 2 else 0) * s) :
    t / 2 ≤ s * |(if b then 1 else 0) - g| + (t - s) * g := by
  subst t
  cases b
  · norm_num
    linarith [mul_le_mul_of_nonneg_left (le_abs_self g) hs]
  · norm_num
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (1 - g)) hs]

theorem row_loss (z : ℕ) (hz : 0 < bits z) {x : Row} (hx : x ∈ (rows p z).support)
    (g : W → ℝ) :
    1 / 2 ≤ loss p z x g + act (aux p) (readyAux p) (z,seen z x) g := by
  rw [loss,← fair,on_dom _ (readyAux p),act,← sum_add_distrib]
  calc
    _ = ∑ y ∈ dom (aux p) (readyAux p) (z,seen z x),
          (law (aux p) (z,seen z x) true y).toReal / 2 := by
      rw [← sum_div,on_dom_one]
    _ ≤ _ := by
      refine sum_le_sum fun y _ ↦ ?_
      rw [mass,fair,out_bit]
      exact bit_loss _ _ _ _ ENNReal.toReal_nonneg (density p z hz hx y)

theorem affine (z : ℕ) (hz : 0 < bits z) {x : Row} (hx : x ∈ (rows p z).support)
    (g : W → ℝ) (r : ℝ) :
    1 / 2 ≤ loss p z x (fun y ↦ r + g y) + |act (aux p) (readyAux p) (z,seen z x) g| := by
  have h := row_loss p z hz hx (fun y ↦ r + g y)
  simp only [act,mul_add,sum_add_distrib,← sum_mul,total,zero_mul,zero_add] at h
  exact h.trans (add_le_add_right (le_abs_self _) _)

private theorem avg_one {X : ℕ → Type} (μ : ∀ z, PMF (X z))
    (fin : ∀ z, (μ z).support.Finite) (z : ℕ) :
    ∑ x ∈ (fin z).toFinset, (μ z x).toReal = 1 := by
  refine Eq.trans (tsum_eq_sum (f := fun x ↦ (μ z x).toReal) (s := (fin z).toFinset) ?_).symm
    (PMF.tsum_toReal _)
  intro x hx
  rw [((μ z).apply_eq_zero_iff _).mpr (fun h ↦ hx ((fin z).mem_toFinset.mpr h)),
    ENNReal.toReal_zero]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem hidden_privacy (hk : HKR S w) (k : Probe) (h : Timely k) {T : ℕ → ℕ}
    (ht : PolynomiallyBounded T) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ (z : ℕ), 0 < bits z → ∀ (J : Type) [Fintype J] (φ : Row → J → W → ℝ)
          (c : Row → J → ℝ) (r : Row → ℝ),
        (∀ x ∈ (rows p z).support,
          Represents (labels p) k (ready p) (z,seen z x) (φ x)) →
        mean (rows p) (finite_rows p) z (fun x ↦ ∑ i, c x i ^ 2) ≤ T z →
        1 / 2 - (ε z : ℝ) ≤ mean (rows p) (finite_rows p) z (fun x ↦
          loss p z x (fun y ↦ r x + ∑ i, c x i * φ x i y)) := by
  obtain ⟨δ,hδ,control⟩ := PairKernel.uniform (aux p) k (readyAux p) (rows p)
    seen (finite_rows p) h (aux_secure p hk) ht
  refine ⟨_,hδ.sqrt,?_⟩
  intro z hz J _ φ c r rep cost
  have sub (x) (hx : x ∈ (rows p z).support) :
      Represents (aux p) k (readyAux p) (z,seen z x) (φ x) := by
    obtain ⟨a,b,e⟩ := rep x hx
    exact ⟨a,b,fun y hy y' hy' ↦ e _ (dom_subset p _ hy) _ (dom_subset p _ hy')⟩
  let g := fun x y ↦ ∑ i, c x i * φ x i y
  let f := fun x ↦ |act (aux p) (readyAux p) (z,seen z x) (g x)|
  have bound : mean (rows p) (finite_rows p) z f ≤ ((δ z).sqrt : ℝ) := by
    let t : ℝ≥0 := ⟨mean (rows p) (finite_rows p) z f,
      sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)⟩
    change (t : ℝ) ≤ ((δ z).sqrt : ℝ)
    apply NNReal.coe_le_coe.mpr
    rw [NNReal.le_sqrt_iff_sq_le]
    exact NNReal.coe_le_coe.mp (by rw [NNReal.coe_pow]; exact control z J φ c sub cost)
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add_right bound _)
  unfold mean
  rw [← sum_add_distrib]
  calc
    _ = ∑ x ∈ (finite_rows p z).toFinset, (rows p z x).toReal * (1 / 2) := by
      rw [← sum_mul,avg_one,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (affine p z hz ((finite_rows p z).mem_toFinset.mp hx) (g x) (r x)) ENNReal.toReal_nonneg

end JointRows.Bee.Hidden
