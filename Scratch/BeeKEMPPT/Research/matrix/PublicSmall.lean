import Scratch.BeeKEMPPT.Research.matrix.PublicCombine

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

theorem add_up (g : Run P bits σ) (h : Inputs g.S g.W m q r) {t : ℝ}
    (limit : ∀ i j v, |rectangle g h.program i j v| ≤ t) :
    |g.publicTotal| ≤ (g.D g.z : ℝ) * ((g.N g.z : ℝ) * (((g.q g.z+1 : ℕ) : ℝ) * t)) := by
  rw [total_eq g h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have many {n : ℕ} (f : Fin n → ℝ) (b : ℝ) (small : ∀ i, f i ≤ b) :
      ∑ i, f i ≤ (n : ℝ) * b := by
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      (sum_le_sum (s := univ) (f := f) (g := fun _ ↦ b) fun i _ ↦ small i)
  refine many _ _ fun j ↦ (abs_sum_le_sum_abs _ _).trans ?_
  refine many _ _ fun v ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact many _ _ fun i ↦ limit i j v

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

variable {B : Indexed.Family TrialRun.Memory} {code : TrialRun.Memory ↪ Word}

theorem one_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B)
    (y b : Bool) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ i j v, |weighted g p.program y b i j v| ≤ ε z := by
  have hd := p.size.height
  have hn := TrialTape.count_time p hd
  have hl := TrialTape.length_time p hd
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (width_time p hd hn hl) (read_time p ht hd hn hl y b)
  have ε := (small.polynomiallyBounded_mul
    (Indexed.count_poly (unary_add' hd hn))).polynomiallyBounded_mul
      (Indexed.count_poly p.size.queries)
  have cap := (unary_mul' (.const 2) (unary_add' p.size.queries (.const 1))).polynomiallyBounded
  refine ⟨_, ε.sqrt.polynomiallyBounded_mul cap, ?_⟩
  intro z k pos up g i j v
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe,
    ← NNReal.sqrt_sq ((2 * (q z + 1) : ℕ) : ℝ≥0), ← NNReal.sqrt_mul]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs,
    NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,NNReal.coe_mul,NNReal.coe_natCast,
    NNReal.coe_mul,NNReal.coe_natCast,law,Nat.cast_mul,Nat.cast_ofNat]
  exact (square g p.program y b i j v).trans (mul_le_mul_of_nonneg_left
    (point_bound g p.program y b pos up i j v) (sq_nonneg _))

theorem public_abs_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        |(original S W m q r B z k).publicTotal| ≤ ε z := by
  obtain ⟨a,ha,A₁⟩ := one_small p hk ht true true
  obtain ⟨b,hb,A₂⟩ := one_small p hk ht false true
  obtain ⟨c,hc,A₃⟩ := one_small p hk ht true false
  obtain ⟨d,hd,A₄⟩ := one_small p hk ht false false
  have sum := (ha.add hb).add (hc.add hd)
  have size := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have width := (TrialTape.count_time p p.size.height).polynomiallyBounded
  have depth := p.size.height.polynomiallyBounded
  refine ⟨_, ((sum.polynomiallyBounded_mul size).polynomiallyBounded_mul
    width).polynomiallyBounded_mul depth, ?_⟩
  intro z k pos up
  let g := original S W m q r B z k
  simp only [NNReal.coe_mul,NNReal.coe_natCast,Pi.add_apply,NNReal.coe_add]
  refine add_up g p fun i j v ↦ ?_
  unfold rectangle
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (A₁ z k pos up i j v) (A₂ z k pos up i j v)))
    ((abs_sub _ _).trans (add_le_add (A₃ z k pos up i j v) (A₄ z k pos up i j v))))

theorem public_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        (original S W m q r B z k).publicTotal ≤ ε z := by
  obtain ⟨ε,hε,small⟩ := public_abs_small p hk ht
  exact ⟨ε,hε,fun z k pos up ↦ (le_abs_self _).trans (small z k pos up)⟩

#print axioms one_small
#print axioms public_abs_small
#print axioms public_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
