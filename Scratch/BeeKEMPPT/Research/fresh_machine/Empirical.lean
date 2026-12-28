module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Innovation
public import Scratch.BeeKEMPPT.Research.fresh_machine.Orientation

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Finset
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee
open scoped NNReal

structure Measure where
  a : ℝ≥0
  b : ℝ≥0
  x : ℝ≥0
  y : ℝ≥0
  visits : ℝ≥0

def Measure.ratio (e : Measure) := adjust e.a e.b e.x e.y e.visits

def Measure.loss (e : Measure) (a b x y visits : ℝ) :=
  |(e.a:ℝ) - a| + |(e.b:ℝ) - b| + |(e.x:ℝ) - x| + |(e.y:ℝ) - y| +
    |(e.visits:ℝ) - visits|/2

theorem ratio_close (e : Measure) (a b x y visits : ℝ) :
    visits * |e.ratio - 1/2| ≤ |x-a|+|y-b| + e.loss a b x y visits := by
  have h := adjust_le e.a.coe_nonneg e.b.coe_nonneg e.x.coe_nonneg e.y.coe_nonneg
    e.visits.coe_nonneg
  have k : 0 ≤ e.ratio ∧ e.ratio ≤ 1 := trim_range _
  have w : |e.ratio - 1/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [k.1,k.2]
  have hv : visits * |e.ratio - 1/2| ≤
      e.visits * |e.ratio - 1/2| + |(e.visits:ℝ)-visits| / 2 := by
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs ((e.visits:ℝ)-visits))
      (abs_nonneg (e.ratio-1/2)),
      mul_le_mul_of_nonneg_left w (abs_nonneg ((e.visits:ℝ)-visits))]
  have one {u v w t : ℝ} : |u-v| ≤ |u-w| + |w-t| + |v-t| := by
    rw [abs_sub_comm v t]
    linarith [abs_sub_le u w v, abs_sub_le w t v]
  unfold Measure.loss
  change (e.visits:ℝ) * |e.ratio - 1/2| ≤ _ at h
  linarith [one (u := e.x) (v := e.a) (w := x) (t := a),
    one (u := e.y) (v := e.b) (w := y) (t := b)]

variable {X : Type} {k : ℕ}
    (μ : PMF X) (s : Sample) (yes no : Menu)

def measureError (pick : X → W → Idx k) (p : ℕ × W) (n : ℕ)
    (e : Idx k → Measure) :=
  min 1 (∑ i, (e i).loss (answer s yes k p false i) (answer s no k p false i)
    (answer s yes k p true i) (answer s no k p true i) (visits μ pick n i))

theorem error_range (pick : X → W → Idx k) (p : ℕ × W) (n : ℕ)
    (e : Idx k → Measure) :
    0 ≤ measureError μ s yes no pick p n e ∧ measureError μ s yes no pick p n e ≤ 1 := by
  unfold measureError
  refine ⟨le_min zero_le_one (sum_nonneg fun _ _ ↦ ?_), min_le_left _ _⟩
  unfold Measure.loss
  positivity

theorem measured_control (pick : X → W → Idx k) (g : X → W → ℝ)
    (p : ℕ × W) (n : ℕ) (e : Idx k → Measure)
    (hg : ∀ x w, 0 ≤ g x w ∧ g x w ≤ 1) :
    |profit μ pick g n (fun i ↦ (e i).ratio) - profit μ pick g n fair| ≤
      (k+1:ℝ) * (width s yes k p + width s no k p) +
      measureError μ s yes no pick p n e := by
  have hr : ∀ i, 0 ≤ (e i).ratio ∧ (e i).ratio ≤ 1 := fun _ ↦ trim_range _
  unfold measureError
  rw [← min_add_add_left]
  apply le_min
  · have hu : ∀ i : Idx k, 0 ≤ fair i ∧ fair i ≤ 1 := fun _ ↦ by norm_num [fair]
    refine (within (profit_range _ _ _ _ hr hg) (profit_range _ _ _ _ hu hg)).trans ?_
    exact le_add_of_nonneg_left
      (mul_nonneg (by positivity) (add_nonneg (width_range _ _ _ _).1 (width_range _ _ _ _).1))
  · refine (compare_avg μ pick g n hr hg).trans ?_
    have h (i : Idx k) := (ratio_close (e i)
      (answer s yes k p false i) (answer s no k p false i)
      (answer s yes k p true i) (answer s no k p true i) (visits μ pick n i)).trans
      (add_le_add_left (add_le_add (width_max _ _ _ _ i) (width_max _ _ _ _ i)) _)
    simpa only [sum_add_distrib,sum_const, card_univ, Idx, Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_succ, ← mul_add] using sum_le_sum (s := univ) (fun i _ ↦ h i)

theorem measured_energy (g h e a b : X → ℝ) (c : ℝ)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (le : ∀ x, |g x-h x| ≤ c*(a x+b x)+e x) :
    |(energy μ g : ℝ) - energy μ h| ≤
      2 * (c*(avg μ a + avg μ b)+avg μ e) := by
  have u (x : X) : |g x^2 - h x^2| ≤ 2 * (c*(a x+b x)+e x) := by
    rw [sq_sub_sq, abs_mul]
    have l := (abs_add_le (g x) (h x)).trans (by linarith [hg x,hh x] : |g x|+|h x| ≤ 2)
    exact mul_le_mul l (le x) (abs_nonneg _) (by norm_num)
  have v (x : X) : |g x^2 - h x^2| ≤ 2 := by
    have vg := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    have vh := pow_le_pow_left₀ (abs_nonneg _) (hh x) 2
    rw [sq_abs] at vg vh
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g x),sq_nonneg (h x)]
  have w := PMF.abs_tsum_toReal_mul_le μ (f := fun x ↦ g x^2 - h x^2) (fun x _ ↦ v x)
  simp only [mul_sub, (sum_square μ _ hg).tsum_sub (sum_square μ _ hh)] at w
  refine w.trans ?_
  have l := avg_integrable μ ha
  have r := avg_integrable μ hb
  have t := avg_integrable μ he
  have si := (avg_integrable μ (fun x ↦ ⟨abs_nonneg _,v x⟩))
  unfold avg
  rw [← l.tsum_add r, ← tsum_mul_left, ← ((l.add r).mul_left c).tsum_add t, ← tsum_mul_left]
  refine si.tsum_le_tsum ?_ ((((l.add r).mul_left c).add t).mul_left 2)
  intro x
  linarith [mul_le_mul_of_nonneg_left (u x) (ENNReal.toReal_nonneg (a := μ x))]

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (showBox : Bool) (size : ℕ → ℕ)

abbrev Measurements (size : ℕ → ℕ) := ∀ z, Row → Idx (size z) → Measure

def approx (d : Reader) (A : Rule size) (E : Measurements size) (z : ℕ) (x : Row) :=
  profit (law p z) (A z x) (expected d z x) (bits z) (fun i ↦ (E z x i).ratio)

def error (A : Rule size) (E : Measurements size) (z : ℕ) (x : Row) :=
  measureError (law p z) (labels p) yes no (A z x) (z,projection showBox z x)
    (bits z) (E z x)

def measuredRemainder (d : Reader) (A : Rule size) (E : Measurements size)
    (z : ℕ) (x : Row) :=
  success (trial (labels p) d true (z,full z x)) - approx p size d A E z x

theorem measured_close (d : Reader) (A : Rule size) (E : Measurements size) (z : ℕ) :
    |(energy (rows p z) (measuredRemainder p size d A E z) : ℝ) -
      score (rows p) full (labels p) d z| ≤ 2 * ((size z + 1 : ℝ) *
        (avg (rows p z) (fun x ↦ width (labels p) yes (size z) (z,projection showBox z x)) +
         avg (rows p z) (fun x ↦ width (labels p) no (size z) (z,projection showBox z x))) +
      avg (rows p z) (error yes no p showBox size A E z)) := by
  apply measured_energy (rows p z) _ (fun x ↦ bias (labels p) d (z,full z x))
  · exact fun x ↦ within (success_range _)
      (profit_range (law p z) (A z x) (expected d z x) (bits z)
        (fun _ ↦ trim_range _) (fun _ _ ↦ success_range _))
  · exact fun _ ↦ abs_bias _ _ _
  · exact fun _ ↦ error_range _ _ _ _ _ _ _ _
  · exact fun _ ↦ width_range _ _ _ _
  · exact fun _ ↦ width_range _ _ _ _
  · intro x
    change |(success (trial (labels p) d true (z,full z x)) - approx p size d A E z x) -
      (success (trial (labels p) d true (z,full z x)) -
        success (trial (labels p) d false (z,full z x)))| ≤ _
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← fair_law p size A]
    exact measured_control _ _ _ _ _ _ _ _ _ (fun _ _ ↦ success_range _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem measured_transfer (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no) :
    ∃ ε, Negligible ε ∧ ∀ (A : Rule size) (E : Measurements size) (d : Reader) (z : ℕ),
      |(energy (rows p z) (measuredRemainder p size d A E z) : ℝ) -
        score (rows p) full (labels p) d z| ≤
        (ε z : ℝ) + 2 * avg (rows p z) (error yes no p showBox size A E z) := by
  have sec := projected_secure p hk se showBox
  obtain ⟨a,ha,ua⟩ := width_small _ _ _ _ _ (ready p) sec hs hy
  obtain ⟨b,hb,ub⟩ := width_small _ _ _ _ _ (ready p) sec hs hn
  have sz : ComputableInPolyTime (fun z ↦ size z + 1) encUnary encUnary := by fun_prop
  have hd := (ha.add hb).polynomiallyBounded_mul sz.polynomiallyBounded
  refine ⟨_,hd.add hd,fun A E d z ↦ ?_⟩
  refine (measured_close yes no p showBox size d A E z).trans ?_
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_succ, NNReal.coe_one]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (ua z) (ub z))
    (by positivity : 0 ≤ (size z+1:ℝ))]

end JointRows.Trained.Branches
