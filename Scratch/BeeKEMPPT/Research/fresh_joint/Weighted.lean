module

public import Scratch.BeeKEMPPT.Research.fresh_joint.Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace JointRows

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

abbrev Draw := ℕ × W → ProbComp W
abbrev Probe := ((ℕ × W) × W) × W → ProbComp Bool
abbrev Efficient (u : Draw) := IsPPTOn (encProd encUnary encBits) encBits u
abbrev Timely (f : Probe) := IsPPTOn
  (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool f

variable (s : Sample) (u : Draw) (f : Probe)

def atWord (r : W) : Reader := fun p ↦ f ((p.1,r),p.2)

def mixed : Reader := fun p ↦ do
  let r ← u p.1
  calibrated s (atWord f r) p

theorem mixed_fast (hs : Ready s) (hu : Efficient u) (hf : Timely f) :
    Fast (mixed s u f) := by
  have yes := hs true
  have no := hs false
  unfold Efficient at hu
  unfold Timely at hf
  unfold Fast
  realize_ppt [mixed,calibrated,atWord,trial]

theorem mixed_law (b : Bool) (p : ℕ × W) :
    ProbComp.eval (trial s (mixed s u f) b p) = (ProbComp.eval (u p)).bind fun r ↦
      ProbComp.eval (trial s (calibrated s (atWord f r)) b p) := by
  simp only [trial,mixed,ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

def direction (p : ℕ × W) (r : W) := bias s (atWord f r) p

def inner (ρ : PMF W) (a t : W → ℝ) :=
  ∑' r, (ρ r).toReal * (a r * t r)

theorem inner_self (ρ : PMF W) (a : W → ℝ) : 0 ≤ inner ρ a a :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)

theorem mixed_bias (p : ℕ × W) : bias s (mixed s u f) p =
    inner (ProbComp.eval (u p)) (direction s f p) (direction s f p) := by
  have sm (b : Bool) : Summable fun r ↦ (ProbComp.eval (u p) r).toReal *
      (ProbComp.eval (trial s (calibrated s (atWord f r)) b p) true).toReal := by
    apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro r _
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [PMF.coe_le_one])
  rw [bias,mixed_law,mixed_law,PMF.bind_apply_toReal_tsum, PMF.bind_apply_toReal_tsum,
    ← (sm true).tsum_sub (sm false)]
  refine tsum_congr fun r ↦ ?_
  rw [← mul_sub, ← sq]
  exact congrArg _ (bias_eq s (atWord f r) p)

theorem mixed_nonneg (p : ℕ × W) : 0 ≤ bias s (mixed s u f) p := by
  rw [mixed_bias]
  exact inner_self _ _

theorem finite_support (hu : Efficient u) (p : ℕ × W) : (ProbComp.eval (u p)).support.Finite := by
  obtain ⟨c,d,g,_,law⟩ := hu.exists_seeded_evaluator
  rw [law,BitString.uniformList,PMF.support_map,PMF.support_map]
  exact Set.Finite.image _ (Set.Finite.image _ (Set.toFinite _))

theorem inner_cauchy (ρ : PMF W) (h : ρ.support.Finite) (a t : W → ℝ) :
    inner ρ a t ^ 2 ≤ inner ρ a a * inner ρ t t := by
  have eq (g k : W → ℝ) :
      inner ρ g k = ∑ r ∈ h.toFinset, (ρ r).toReal * (g r * k r) := by
    apply tsum_eq_sum
    intro r hr
    rw [(ρ.apply_eq_zero_iff r).mpr (fun e ↦ hr (h.mem_toFinset.mpr e)), ENNReal.toReal_zero,
      zero_mul]
  rw [eq,eq,eq]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _))
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

theorem inner_scale (ρ : PMF W) (a t : W → ℝ) (b : ℝ) :
    inner ρ (fun r ↦ b * a r) t = b * inner ρ a t := by
  unfold inner
  rw [← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

theorem inner_comm (ρ : PMF W) (a t : W → ℝ) : inner ρ a t = inner ρ t a :=
  tsum_congr fun _ ↦ congrArg _ (mul_comm _ _)

def loss (ρ : PMF W) (t : W → ℝ) (d K : ℝ) (a : W → ℝ) :=
  (d - inner ρ a t) ^ 2 + inner ρ a a / K

private theorem scalar_le {x y z K : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hk : 0 < K)
    (hc : x ^ 2 ≤ y * z) (d : ℝ) :
    d ^ 2 / (1 + K * z) ≤ (d - x) ^ 2 + y / K := by
  have hh : ((d - x) * x) ^ 2 ≤ (K * z * (d - x) ^ 2) * (y / K) := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    exact le_of_eq (by field_simp)
  have cross := two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) hh
  apply (div_le_iff₀ (by positivity : 0 < 1 + K * z)).mpr
  have eq : ((d - x) ^ 2 + y / K) * (1 + K * z) - d ^ 2 =
      (K * z * (d - x) ^ 2 + y / K - 2 * ((d - x) * x)) + (y * z - x ^ 2) := by
    field_simp
    ring
  rw [← sub_nonneg,eq]
  exact add_nonneg (sub_nonneg.mpr cross) (sub_nonneg.mpr hc)

theorem minimum (ρ : PMF W) (h : ρ.support.Finite) (t : W → ℝ) (d : ℝ)
    {K : ℝ} (hk : 0 < K) :
    IsLeast (Set.range (loss ρ t d K)) (d ^ 2 / (1 + K * inner ρ t t)) := by
  constructor
  · refine ⟨fun r ↦ (K * d / (1 + K * inner ρ t t)) * t r, ?_⟩
    have ht := inner_self ρ t
    unfold loss
    rw [inner_scale,inner_scale,inner_comm ρ t (fun r ↦ (K * d / (1 + K * inner ρ t t)) * t r),
      inner_scale]
    field_simp
    ring
  · rintro _ ⟨a,rfl⟩
    exact scalar_le (inner_self ρ a) (inner_self ρ t) hk (inner_cauchy ρ h a t) d

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v w : ∀ z, X z → W)
    (d : Reader) (K : ∀ z, X z → ℝ≥0)

def remainder (z : ℕ) (x : X z) :=
  bias s d (z,w z x) ^ 2 / (1 + K z x * bias s (mixed s u f) (z,v z x))

theorem remainder_min (hu : Efficient u) (z : ℕ) (x : X z) (hk : 0 < K z x) :
    IsLeast (Set.range (loss (ProbComp.eval (u (z,v z x))) (direction s f (z,v z x))
      (bias s d (z,w z x)) (K z x))) (remainder s u f v w d K z x) := by
  rw [remainder,mixed_bias]
  exact minimum _ (finite_support u hu _) _ _ (NNReal.coe_pos.mpr hk)

theorem remainder_nonneg (z : ℕ) (x : X z) : 0 ≤ remainder s u f v w d K z x :=
  div_nonneg (sq_nonneg _) (add_nonneg zero_le_one
    (mul_nonneg (K z x).val_nonneg (mixed_nonneg _ _ _ _)))

theorem remainder_bound (z : ℕ) (x : X z) :
    remainder s u f v w d K z x ≤ bias s d (z,w z x) ^ 2 := by
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right
    (mul_nonneg (K z x).val_nonneg (mixed_nonneg _ _ _ _)))

theorem bias_sq_bound (p : ℕ × W) : bias s d p ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_bias _ _ _) 2).trans (by norm_num)

theorem remainder_covers (z : ℕ) (x : X z) {T : ℕ} (hk : K z x ≤ T) :
    bias s d (z,w z x) ^ 2 ≤
      remainder s u f v w d K z x + T * bias s (mixed s u f) (z,v z x) := by
  let a := remainder s u f v w d K z x
  let b := bias s (mixed s u f) (z,v z x)
  have hb : 0 ≤ b := mixed_nonneg _ _ _ _
  have ha : a ≤ 1 := (remainder_bound _ _ _ _ _ _ _ _ _).trans (bias_sq_bound _ _ _)
  have pos : 0 < 1 + K z x * b := by positivity
  calc
    _ = a * (1 + K z x * b) := (div_mul_cancel₀ _ pos.ne').symm
    _ = a + (a * K z x) * b := by ring
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hb)
      exact (mul_le_of_le_one_left (K z x).val_nonneg ha).trans (by exact_mod_cast hk)

def reduced (z : ℕ) : ℝ≥0 :=
  ⟨∑' x, (μ z x).toReal * remainder s u f v w d K z x,
    tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (remainder_nonneg _ _ _ _ _ _ _ z x)⟩

theorem reduced_le (z : ℕ) : reduced s u f μ v w d K z ≤ score μ w s d z := by
  apply NNReal.coe_le_coe.mp
  refine PMF.tsum_toReal_mul_mono_support (μ z) ?_ ?_ fun x _ ↦ remainder_bound _ _ _ _ _ _ _ z x
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_of_nonneg (remainder_nonneg _ _ _ _ _ _ _ _ _)]
    exact (remainder_bound _ _ _ _ _ _ _ _ _).trans (bias_sq_bound _ _ _)
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact bias_sq_bound _ _ _

theorem score_le (z : ℕ) {T : ℕ} (hk : ∀ x, K z x ≤ T) :
    score μ w s d z ≤ reduced s u f μ v w d K z + T * gap μ v s (mixed s u f) z := by
  have sm := PMF.summable_toReal_mul_of_abs_le (μ z) _ (C := 1)
    (fun x _ ↦ abs_bias s (mixed s u f) (z,v z x))
  have sr : Summable fun x ↦ (μ z x).toReal * remainder s u f v w d K z x := by
    apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_of_nonneg (remainder_nonneg _ _ _ _ _ _ _ _ _)]
    exact (remainder_bound _ _ _ _ _ _ _ _ _).trans (bias_sq_bound _ _ _)
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,gap,Game.coe_advantage,
    Game.coe_succProbability,Game.coe_succProbability,signed]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))
  change (∑' x, (μ z x).toReal * bias s d (z,w z x) ^ 2) ≤
    (∑' x, (μ z x).toReal * remainder s u f v w d K z x) + _
  rw [← tsum_mul_left, ← sr.tsum_add (sm.mul_left (T : ℝ))]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) ?_ (sr.add (sm.mul_left (T : ℝ)))
  · rw [mul_left_comm (T : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (remainder_covers _ _ _ _ _ _ _ z x (hk x))
      ENNReal.toReal_nonneg
  · apply PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
    intro x _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact bias_sq_bound _ _ _

theorem reduction (hs : Ready s) (hu : Efficient u) (hf : Timely f) (hv : Secure μ v s)
    {T : ℕ → ℕ} (ht : PolynomiallyBounded T) (hk : ∀ z x, K z x ≤ T z) :
    Secure μ w s ↔ ∀ t, Fast t → Negligible (reduced s u f μ v w t K) := by
  rw [secure_iff _ _ _ hs]
  have low := (hv _ (mixed_fast s u f hs hu hf)).polynomiallyBounded_mul ht
  exact ⟨fun h t he ↦ negligible_of_le (h t he) (reduced_le _ _ _ _ _ _ _ _),
    fun h t he ↦ negligible_of_le ((h t he).add low) (fun z ↦ score_le _ _ _ _ _ _ _ _ z (hk z))⟩

end JointRows

namespace JointRows.Bee

open Cslib Cslib.Crypto
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

theorem honest_share (z : ℕ) (t y : Fin (S.pairs z).length → Bool) :
    p.program.share (z,(p.program.pair (z,List.ofFn t)).1,(p.program.pair (z,List.ofFn y)).2) =
      p.program.share (z,(p.program.pair (z,List.ofFn y)).1,(p.program.pair (z,List.ofFn t)).2) :=
  by
    simp only [p.good.keys z, p.good.share z]
    rw [← S.pointwise z y, ← S.pointwise z t, (S.K z).symmetry]

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem weighted_scalar (hk : HKR S w) (se : SingleCPA S w)
    (u : Draw) (f : Probe) (hu : Efficient u) (hf : Timely f)
    (K : ℕ → Row → ℝ≥0) {T : ℕ → ℕ} (ht : PolynomiallyBounded T) (h : ∀ z x, K z x ≤ T z) :
    Secure (rows p) full (labels p) ↔
      ∀ d, Fast d → Negligible (reduced (labels p) u f (rows p) seen full d K) :=
  reduction _ _ _ _ _ _ _ (ready p) hu hf (public_secure p hk se) ht h

private theorem finite_bind {A B : Type} {p : PMF A} (h : p.support.Finite)
    {f : A → PMF B} (hf : ∀ x, (f x).support.Finite) : (p.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact h.biUnion (fun x _ ↦ hf x)

private theorem finite_coins (n : ℕ) : (BitString.uniformList n).support.Finite := by
  rw [BitString.uniformList,PMF.support_map]
  exact Set.Finite.image _ (Set.toFinite _)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem finite_rows (z : ℕ) : (rows p z).support.Finite := by
  simp only [rows,gen,ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,
    PMF.bind_bind,PMF.pure_bind]
  refine finite_bind (finite_coins _) fun _ ↦ finite_bind (finite_coins _) fun _ ↦
    finite_bind (finite_coins _) fun _ ↦ finite_bind (finite_coins _) fun _ ↦ ?_
  rw [PMF.support_pure]
  exact Set.finite_singleton _

def fit (u : Draw) (f : Probe) (d : Reader) (K : ℕ → Row → ℝ≥0)
    (a : ℕ → Row → W → ℝ) (z : ℕ) :=
  ∑' x, (rows p z x).toReal *
    loss (ProbComp.eval (u (z,seen z x))) (direction (labels p) f (z,seen z x))
      (bias (labels p) d (z,full z x)) (K z x) (a z x)

theorem joint_bound (hk : HKR S w) (se : SingleCPA S w)
    (u : Draw) (f : Probe) (hu : Efficient u) (hf : Timely f)
    {T : ℕ → ℕ} (ht : PolynomiallyBounded T) :
    ∃ ε, Negligible ε ∧ ∀ (d : Reader) (K : ℕ → Row → ℝ≥0),
      (∀ z x, 0 < K z x) → (∀ z x, K z x ≤ T z) → ∀ (a : ℕ → Row → W → ℝ) z,
        (gap (rows p) full (labels p) d z : ℝ) ^ 2 ≤
          (score (rows p) full (labels p) d z : ℝ) ∧
        (score (rows p) full (labels p) d z : ℝ) ≤ fit p u f d K a z + ε z := by
  have hf' := mixed_fast (labels p) u f (ready p) hu hf
  refine ⟨_,(public_secure p hk se _ hf').polynomiallyBounded_mul ht,?_⟩
  intro d K pos bounded a z
  constructor
  · exact_mod_cast gap_sq (rows p) full (labels p) d z
  · have ub := NNReal.coe_le_coe.mpr
      (score_le (labels p) u f (rows p) seen full d K z (bounded z))
    rw [NNReal.coe_add] at ub
    refine ub.trans (add_le_add ?_ le_rfl)
    have sm (g : Row → ℝ) : Summable (fun x ↦ (rows p z x).toReal * g x) := by
      apply summable_of_ne_finset_zero (s := (finite_rows p z).toFinset)
      intro x hx
      rw [((rows p z).apply_eq_zero_iff x).mpr (fun h ↦ hx ((finite_rows p z).mem_toFinset.mpr h)),
        ENNReal.toReal_zero,zero_mul]
    refine Probability.PMF.tsum_toReal_mul_mono_support _ (sm _) (sm _) fun x _ ↦ ?_
    exact (remainder_min (labels p) u f seen full d K hu z x (pos z x)).2 ⟨a z x,rfl⟩

end JointRows.Bee

#print axioms JointRows.remainder_min
#print axioms JointRows.Bee.honest_share
#print axioms JointRows.Bee.weighted_scalar
#print axioms JointRows.Bee.joint_bound
