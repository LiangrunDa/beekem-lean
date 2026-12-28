import Scratch.BeeKEMPPT.Research.fresh_joint.Weighted

noncomputable section

namespace JointRows.PairKernel

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Finset
open scoped NNReal

variable (s : Sample) (k : Probe)

def linked (b : Bool) : Reader := fun p ↦ do
  let y ← s b p.1
  k (p,y)

theorem linked_fast (hs : Ready s) (hk : Timely k) (b : Bool) :
    Fast (linked s k b) := by
  have hb := hs b
  unfold Timely at hk
  unfold Fast
  realize_ppt [linked]

def prob (p : ℕ × W) (y z : W) : ℝ := (ProbComp.eval (k ((p,y),z)) true).toReal

def law (p : ℕ × W) (b : Bool) := ProbComp.eval (s b p)

def dom (hs : Ready s) (p : ℕ × W) : Finset W :=
  (finite_support _ (hs true) p).toFinset ∪ (finite_support _ (hs false) p).toFinset

def mass (p : ℕ × W) (y : W) : ℝ :=
  (law s p true y).toReal - (law s p false y).toReal

variable (hs : Ready s)

def act (p : ℕ × W) (f : W → ℝ) : ℝ := ∑ y ∈ dom s hs p, mass s p y * f y

theorem inside (p : ℕ × W) (b : Bool) {y : W} (h : y ∈ (law s p b).support) :
    y ∈ dom s hs p := by
  cases b <;> simp only [dom, mem_union, Set.Finite.mem_toFinset]
  · exact Or.inr h
  · exact Or.inl h

theorem on_dom (p : ℕ × W) (b : Bool) (f : W → ℝ) :
    (∑' y, (law s p b y).toReal * f y) = ∑ y ∈ dom s hs p, (law s p b y).toReal * f y := by
  apply tsum_eq_sum
  intro y hy
  rw [((law s p b).apply_eq_zero_iff y).mpr fun h ↦ hy (inside s hs p b h),
    ENNReal.toReal_zero,zero_mul]

theorem on_dom_one (p : ℕ × W) (b : Bool) :
    ∑ y ∈ dom s hs p, (law s p b y).toReal = 1 := by
  simpa using (on_dom s hs p b (fun _ ↦ 1)).symm.trans
    (by simp)

theorem total (p : ℕ × W) : ∑ y ∈ dom s hs p, mass s p y = 0 := by
  simp only [mass,sum_sub_distrib,on_dom_one s hs,sub_self]

theorem linear (p : ℕ × W) (d : Reader) :
    bias s d p = act s hs p (fun y ↦ (ProbComp.eval (d (p,y)) true).toReal) := by
  simp only [bias,trial,ProbComp.eval_bind,PMF.bind_apply_toReal_tsum]
  unfold act mass
  simp only [sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (on_dom s hs p true _) (on_dom s hs p false _)

def energy (p : ℕ × W) :=
  bias s (linked s k true) p - bias s (linked s k false) p

theorem two_draws (p : ℕ × W) :
    energy s k p = act s hs p (fun y ↦ act s hs p (prob k p y)) := by
  rw [energy,linear s hs,linear s hs]
  change (∑ y ∈ dom s hs p, mass s p y * _) - (∑ y ∈ dom s hs p, mass s p y * _) = _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sub]
  congr 1
  exact linear s hs p (atWord k y)

variable {I : Type} [Fintype I]

/-- The row and column shifts need not be computable. -/
def Represents (p : ℕ × W) (φ : I → W → ℝ) :=
  ∃ a b : W → ℝ, ∀ y ∈ dom s hs p, ∀ z ∈ dom s hs p,
    prob k p y z = (∑ i, φ i y * φ i z) + a y + b z

theorem gram (p : ℕ × W) (φ : I → W → ℝ) (h : Represents s k hs p φ) :
    energy s k p = ∑ i, act s hs p (φ i) ^ 2 := by
  obtain ⟨a,b,h⟩ := h
  rw [two_draws s k hs]
  let t := dom s hs p
  have inner (y) (hy : y ∈ t) :
      act s hs p (prob k p y) = (∑ i, φ i y * act s hs p (φ i)) + act s hs p b := by
    unfold act
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    conv_rhs => rw [← sum_add_distrib]
    have hz : ∑ z ∈ t, mass s p z * a y = 0 := by
      rw [← sum_mul,total s hs,zero_mul]
    refine (sum_congr rfl (g := fun z ↦
      ((∑ i, φ i y * (mass s p z * φ i z)) + mass s p z * b z) +
        mass s p z * a y) fun z hz' ↦ ?_).trans ?_
    · rw [h y hy z hz',mul_add,mul_add,mul_sum]
      have swap : ∀ i, mass s p z * (φ i y * φ i z) = φ i y * (mass s p z * φ i z) :=
        fun _ ↦ by ring
      simp_rw [swap]
      ring
    · rw [sum_add_distrib,hz,add_zero]
  change (∑ y ∈ t, mass s p y * act s hs p (prob k p y)) = _
  simp_rw [sq]
  refine (sum_congr rfl (g := fun y ↦ mass s p y *
      ((∑ i, φ i y * act s hs p (φ i)) + act s hs p b)) fun y hy ↦
      congrArg _ (inner y hy)).trans ?_
  simp only [mul_add,mul_sum,sum_add_distrib,← mul_assoc]
  rw [← sum_mul,total s hs,zero_mul,add_zero,sum_comm]
  simp_rw [← sum_mul]
  rfl

theorem linear_cost (p : ℕ × W) (φ : I → W → ℝ) (h : Represents s k hs p φ) (c : I → ℝ) :
    act s hs p (fun y ↦ ∑ i, c i * φ i y) ^ 2 ≤
      (∑ i, c i ^ 2) * energy s k p := by
  have swap (y i) : mass s p y * (c i * φ i y) = c i * (mass s p y * φ i y) := by ring
  rw [gram s k hs p φ h]
  conv_lhs =>
    unfold act
    simp only [mul_sum, swap]
    rw [sum_comm]
    simp only [← mul_sum]
  exact sum_mul_sq_le_sq_mul_sq univ c (fun i ↦ act s hs p (φ i))

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (hμ : ∀ z, (μ z).support.Finite)

def mean (z : ℕ) (f : X z → ℝ) : ℝ :=
  ∑ x ∈ (hμ z).toFinset, (μ z x).toReal * f x

theorem mean_signed (d : Reader) (z : ℕ) :
    mean μ hμ z (fun x ↦ bias s d (z,v z x)) =
    (rate μ v s d true z true).toReal - (rate μ v s d false z true).toReal := by
  rw [signed]
  symm
  apply tsum_eq_sum
  intro x hx
  rw [((μ z).apply_eq_zero_iff x).mpr fun h ↦ hx ((hμ z).mem_toFinset.mpr h),
    ENNReal.toReal_zero,zero_mul]

def budget (z : ℕ) := gap μ v s (linked s k true) z + gap μ v s (linked s k false) z

include hs in
theorem small (hk : Timely k) (sec : Secure μ v s) :
    Negligible (budget s k μ v) :=
  (sec _ (linked_fast s k hs hk true)).add (sec _ (linked_fast s k hs hk false))

theorem total_energy (z : ℕ) :
    mean μ hμ z (fun x ↦ energy s k (z,v z x)) ≤ (budget s k μ v z : ℝ) := by
  have e :
      mean μ hμ z (fun x ↦ energy s k (z,v z x)) =
      mean μ hμ z (fun x ↦ bias s (linked s k true) (z,v z x)) -
      mean μ hμ z (fun x ↦ bias s (linked s k false) (z,v z x)) := by
    simp only [mean,energy,mul_sub,sum_sub_distrib]
  rw [e,mean_signed,mean_signed,budget,NNReal.coe_add]
  simp only [gap,Game.coe_advantage,Game.coe_succProbability]
  exact sub_le_iff_le_add.mpr (by
    linarith [le_abs_self ((rate μ v s (linked s k true) true z true).toReal -
      (rate μ v s (linked s k true) false z true).toReal),
      neg_le_abs ((rate μ v s (linked s k false) true z true).toReal -
      (rate μ v s (linked s k false) false z true).toReal)])

theorem charge (z : ℕ) (cost value : X z → ℝ)
    (nn : ∀ x ∈ (μ z).support, 0 ≤ cost x)
    (en : ∀ x ∈ (μ z).support, 0 ≤ energy s k (z,v z x))
    (pay : ∀ x ∈ (μ z).support, value x ^ 2 ≤ cost x * energy s k (z,v z x)) :
    mean μ hμ z (fun x ↦ |value x|) ^ 2 ≤
      mean μ hμ z cost * (budget s k μ v z : ℝ) := by
  have c : 0 ≤ mean μ hμ z cost :=
    sum_nonneg fun i hi ↦ mul_nonneg ENNReal.toReal_nonneg (nn i ((hμ z).mem_toFinset.mp hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_energy s k μ v hμ z) c)
  unfold mean
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x hx ↦ mul_nonneg ENNReal.toReal_nonneg (nn x ((hμ z).mem_toFinset.mp hx)))
    (fun x hx ↦ mul_nonneg ENNReal.toReal_nonneg (en x ((hμ z).mem_toFinset.mp hx))) ?_
  intro x hx
  rw [mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_left (pay x ((hμ z).mem_toFinset.mp hx)) (sq_nonneg _)).trans
    (le_of_eq (by ring))

/-- Each row may use a different decomposition. Only the two-input test is fixed. -/
theorem uniform (hk : Timely k) (sec : Secure μ v s)
    {T : ℕ → ℕ} (ht : PolynomiallyBounded T) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ (z : ℕ) (J : Type) [Fintype J] (φ : X z → J → W → ℝ) (c : X z → J → ℝ),
        (∀ x ∈ (μ z).support, Represents s k hs (z,v z x) (φ x)) →
        mean μ hμ z (fun x ↦ ∑ i, c x i ^ 2) ≤ T z →
        mean μ hμ z (fun x ↦ |act s hs (z,v z x) (fun y ↦ ∑ i, c x i * φ x i y)|) ^ 2 ≤
          (ε z : ℝ) := by
  refine ⟨_,(small s k hs μ v hk sec).polynomiallyBounded_mul ht,?_⟩
  intro z J _ φ c hf hc
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine (charge s k μ v hμ z (fun x ↦ ∑ i, c x i ^ 2)
    (fun x ↦ act s hs (z,v z x) (fun y ↦ ∑ i, c x i * φ x i y))
    (fun _ _ ↦ by positivity) ?_
    (fun x hx ↦ linear_cost s k hs _ _ (hf x hx) (c x))).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  intro x hx
  rw [gram s k hs _ _ (hf x hx)]
  positivity

end JointRows.PairKernel
