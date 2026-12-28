import Scratch.BeeKEMPPT.Research.matrix.PublicBaseline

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

theorem baseline_sum (g : Run P bits σ) (hd : 0 < g.N g.z → 0 < g.D g.z) {t : ℝ}
    (limit : ∀ pick : g.Common → Data g, (𝔼 c, (proxyMean g c (pick c))^2) ≤ t) :
    g.baselineEnergy hd ≤ ((g.N g.z : ℝ) * ((g.q g.z+1 : ℕ) : ℝ)) * t := by
  rw [Run.baselineEnergy,expect_sum_comm]
  refine (sum_le_sum (g := fun _ ↦ t) fun x _ ↦ ?_).trans ?_
  · simp only [baseline_eq]
    exact limit (selected g hd x)
  · simp [Run.Site,Wide.Slot]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

variable {B : Indexed.Family TrialRun.Memory} {code : TrialRun.Memory ↪ Word}

theorem one_selected (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B)
    (y b : Bool) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ pick : g.Common → Data g, (𝔼 c, (wgap g y b c (pick c))^2) ≤ ε z := by
  have hd := p.size.height
  have hn := TrialTape.count_time p hd
  have hl := TrialTape.length_time p hd
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (width_time p hd hn hl) (read_time p ht hd hn hl y b)
  have ε := (small.polynomiallyBounded_mul
    (Indexed.count_poly (unary_add' hd hn))).polynomiallyBounded_mul
      (Indexed.count_poly p.size.queries)
  have cap := (unary_mul' (.const 2) (unary_add' p.size.queries (.const 1))).polynomiallyBounded
  refine ⟨_, ε.polynomiallyBounded_mul (cap.mul cap), ?_⟩
  intro z k pos up g pick
  simp only [NNReal.coe_mul,NNReal.coe_natCast,law]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [← pow_two]
  exact wadaptive g p y b pos up pick

theorem proxy_selected (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ pick : g.Common → Data g, (𝔼 c, (proxyMean g c (pick c))^2) ≤ ε z := by
  obtain ⟨a,ha,A₁⟩ := one_selected p hk ht true true
  obtain ⟨b,hb,A₂⟩ := one_selected p hk ht false true
  obtain ⟨c,hc,A₃⟩ := one_selected p hk ht true false
  obtain ⟨d,hd,A₄⟩ := one_selected p hk ht false false
  have sum := (ha.add hb).add (hc.add hd)
  refine ⟨_,sum.polynomiallyBounded_mul (.const 4), ?_⟩
  intro z k pos up g pick
  simp only [NNReal.coe_mul,Pi.add_apply,NNReal.coe_add,Nat.cast_ofNat]
  exact (proxyMean_bound g pick).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (A₁ z k pos up pick) (A₂ z k pos up pick))
      (add_le_add (A₃ z k pos up pick) (A₄ z k pos up pick))) (by norm_num))

theorem baseline_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ hd, g.baselineEnergy hd ≤ ε z := by
  obtain ⟨a,ha,lim⟩ := proxy_selected p hk ht
  have size := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have width := (TrialTape.count_time p p.size.height).polynomiallyBounded
  refine ⟨_,ha.polynomiallyBounded_mul (width.mul size),?_⟩
  intro z k pos up g hd
  simp only [NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_mul]
  exact baseline_sum g hd (lim z k pos up)

theorem switched_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ hd, |g.chosenTotal hd - g.privateTotal| ≤ ε z := by
  obtain ⟨a,ha,lim⟩ := baseline_small p hk ht
  have size := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have width := (TrialTape.count_time p p.size.height).polynomiallyBounded
  refine ⟨_,(ha.polynomiallyBounded_mul (width.mul size)).sqrt, ?_⟩
  intro z k pos up g hd
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs,
    NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_mul]
  exact (g.chosen_bound hd).trans (mul_le_mul_of_nonneg_left (lim z k pos up hd)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

#print axioms proxy_selected
#print axioms baseline_small
#print axioms switched_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
