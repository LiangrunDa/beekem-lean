import Scratch.BeeKEMPPT.Research.matrix.PublicCombine
import Scratch.BeeKEMPPT.Research.moments.TrialPairClose

/-! Public replacement without the first replay. The same estimate holds
against all unit-bounded weights on the common fields. -/

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public.Mean

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 880000

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type}

section Fixed
variable (g : Run P bits σ)

def value : ℝ :=
  𝔼 p, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
    Run.Scene.gap (g := g) ⟨p,o,f,t,u,a,b,k⟩ false

def kernel (p : g.Fixed) : ℝ :=
  𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
    Run.Scene.gap (g := g) ⟨p,o,f,t,u,a,b,k⟩ false

variable (w : g.Fixed → ℝ)

def cell (C : Local) (y b : Bool)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :=
  𝔼 p, 𝔼 a, 𝔼 t, 𝔼 u,
    w p * pointGap g C y b a p t u g.k i.val j.val v.val

def four (C : Local) (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :=
  (cell g w C true true i j v - cell g w C false true i j v) -
  (cell g w C true false i j v - cell g w C false false i j v)

theorem sum_eq (h : Inputs g.S g.W m q r) :
    (𝔼 p, w p * kernel g p) = ∑ j, ∑ v, ∑ i, four g w h.program i j v := by
  have he := Public.order g (fun s _ ↦ w s.p * s.gap false)
  simp only [Fintype.expect_const] at he
  unfold kernel
  simp only [mul_expect]
  refine he.trans ?_
  simp only [Run.Scene.gap_sum,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [four,cell,gap_value g h,combine,mul_sub,expect_sub_distrib,mul_expect]
  rfl

theorem square (hw : ∀ p, |w p| ≤ 1) (C : Local) (y b : Bool)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    cell g w C y b i j v ^ 2 ≤
      (𝔼 a, 𝔼 p, 𝔼 t, 𝔼 u, (pointGap g C y b a p t u g.k i.val j.val v.val)^2) := by
  rw [expect_comm]
  unfold cell
  refine (mean_sq _).trans (expect_le_expect fun p _ ↦ ?_)
  refine (mean_sq _).trans (expect_le_expect fun a _ ↦ ?_)
  refine (mean_sq _).trans (expect_le_expect fun t _ ↦ ?_)
  refine (mean_sq _).trans (expect_le_expect fun u _ ↦ ?_)
  rw [mul_pow,← sq_abs (w p)]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hw p))

end Fixed

theorem sum_bound (g : Run P bits σ) (w : g.Fixed → ℝ)
    (h : Inputs g.S g.W m q r) {t : ℝ}
    (limit : ∀ i j v, |four g w h.program i j v| ≤ t) :
    |𝔼 p, w p * kernel g p| ≤ (g.D g.z : ℝ) * ((g.N g.z : ℝ) * (((g.q g.z+1 : ℕ) : ℝ) * t)) := by
  rw [sum_eq g w h]
  have many {n : ℕ} (f : Fin n → ℝ) (b : ℝ) (small : ∀ i, |f i| ≤ b) :
      |∑ i, f i| ≤ (n:ℝ) * b := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      (sum_le_sum (s := univ) (f := fun i ↦ |f i|) (g := fun _ ↦ b) fun i _ ↦ small i)
  exact many _ _ fun j ↦ many _ _ fun v ↦ many _ _ fun i ↦ limit i j v

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

variable {A : Indexed.Family TrialRun.Memory} {code : TrialRun.Memory ↪ Word}

theorem cell_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code A)
    (y b : Bool) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r A z k
        ∀ w : g.Fixed → ℝ, (∀ x, |w x| ≤ 1) →
          ∀ i j v, |cell g w p.program y b i j v| ≤ ε z := by
  have hd := p.size.height
  have hn := TrialTape.count_time p hd
  have hl := TrialTape.length_time p hd
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (width_time p hd hn hl) (read_time p ht hd hn hl y b)
  have ε := (small.polynomiallyBounded_mul
    (Indexed.count_poly (unary_add' hd hn))).polynomiallyBounded_mul
      (Indexed.count_poly p.size.queries)
  refine ⟨_, ε.sqrt, ?_⟩
  intro z k pos up g w hw i j v
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs,
    NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_mul,NNReal.coe_natCast,law]
  exact (square g w hw p.program y b i j v).trans (point_bound g p.program y b pos up i j v)

theorem uniform_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code A) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r A z k
        ∀ w : g.Fixed → ℝ, (∀ x, |w x| ≤ 1) →
          |𝔼 x, w x * kernel g x| ≤ ε z := by
  obtain ⟨a,ha,A₁⟩ := cell_small p hk ht true true
  obtain ⟨b,hb,A₂⟩ := cell_small p hk ht false true
  obtain ⟨c,hc,A₃⟩ := cell_small p hk ht true false
  obtain ⟨d,hd,A₄⟩ := cell_small p hk ht false false
  have sum := (ha.add hb).add (hc.add hd)
  have size := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have width := (TrialTape.count_time p p.size.height).polynomiallyBounded
  have depth := p.size.height.polynomiallyBounded
  refine ⟨_, ((sum.polynomiallyBounded_mul size).polynomiallyBounded_mul
    width).polynomiallyBounded_mul depth, ?_⟩
  intro z k pos up g w hw
  simp only [NNReal.coe_mul,NNReal.coe_natCast,Pi.add_apply,NNReal.coe_add]
  refine sum_bound g w p fun i j v ↦ ?_
  unfold four
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (A₁ z k pos up w hw i j v) (A₂ z k pos up w hw i j v)))
    ((abs_sub _ _).trans (add_le_add (A₃ z k pos up w hw i j v) (A₄ z k pos up w hw i j v))))

theorem total_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code A) :
    Upper q (fun z k ↦ |value (original S W m q r A z k)|) := by
  obtain ⟨ε,hε,H⟩ := uniform_small p hk ht
  refine ⟨ε,hε,?_⟩
  intro z k pos up
  simpa only [one_mul,value,kernel] using H z k pos up (fun _ ↦ 1) (fun _ ↦ by norm_num)

theorem abs_kernel_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code A) :
    Upper q (fun z k ↦ 𝔼 x, |kernel (original S W m q r A z k) x|) := by
  obtain ⟨ε,hε,H⟩ := uniform_small p hk ht
  refine ⟨ε,hε,?_⟩
  intro z k pos up
  let g := original S W m q r A z k
  let w (x : g.Fixed) := if 0 ≤ kernel g x then (1:ℝ) else -1
  have hw (x : g.Fixed) : |w x| ≤ 1 := by
    unfold w
    split <;> norm_num
  have hs (x : g.Fixed) : w x * kernel g x = |kernel g x| := by
    unfold w
    split
    next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  have H' := H z k pos up w hw
  change |𝔼 x, w x * kernel g x| ≤ (ε z : ℝ) at H'
  simp only [hs] at H'
  exact (le_abs_self _).trans H'

#print axioms sum_eq
#print axioms square
#print axioms sum_bound
#print axioms cell_small
#print axioms uniform_small
#print axioms total_small
#print axioms abs_kernel_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public.Mean
