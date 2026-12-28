module

public import Scratch.BeeKEMPPT.Research.fresh_machine.SampleTransfer
public import CslibFrontier.Crypto.Negligible.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches.Campaign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open ComputableInPolyTime
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee
open scoped NNReal Topology

structure Design where
  showBox : Bool
  size : ℕ → ℕ
  yes : Menu
  no : Menu
  act : Rule size
  time : ComputableInPolyTime size encUnary encUnary
  yes_time : Uniform yes
  no_time : Uniform no

def base : Design where
  showBox := false
  size := fun _ ↦ 0
  yes := bitProbe
  no := bitProbe
  act := fun _ _ _ _ ↦ 0
  time := .const 0
  yes_time := bit_uniform
  no_time := bit_uniform

def scale (j z : ℕ) := (z+1)^(j+1)

theorem scale_time (j : ℕ) : ComputableInPolyTime (scale j) encUnary encUnary :=
  (unary_pow (j+1)).comp (unary_add' id' (.const 1))

theorem scale_pos (j z : ℕ) : 0 < scale j z := by unfold scale; positivity

def length (bits : ℕ → ℕ) (T : Design) (j z : ℕ) :=
  ((T.size z+1) * (4 + bits z) * scale j z)^2

theorem length_time {bits : ℕ → ℕ} (ht : ComputableInPolyTime bits encUnary encUnary)
    (T : Design) (j : ℕ) : ComputableInPolyTime (length bits T j) encUnary encUnary :=
  (unary_pow 2).comp (unary_mul' (unary_mul' (unary_add' T.time (.const 1))
      (unary_add' (.const 4) ht)) (scale_time j))

theorem length_pos (bits : ℕ → ℕ) (T : Design) (j z : ℕ) : 0 < length bits T j z := by
  unfold length
  have := scale_pos j z
  positivity

theorem rate_bound (bits : ℕ → ℕ) (T : Design) (j z : ℕ) :
    (T.size z+1:ℝ) * (4+bits z/2:ℝ) / Real.sqrt (length bits T j z) ≤ 1 / (scale j z:ℝ) := by
  have hz : 0 < (scale j z:ℝ) := by exact_mod_cast scale_pos j z
  simp only [length,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Real.sqrt_sq (by positivity : 0 ≤ ((T.size z:ℝ)+1)*(4+(bits z:ℝ))*(scale j z:ℝ))]
  rw [div_le_div_iff₀ (by positivity) hz,one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [(by positivity : 0 ≤ (bits z:ℝ))]) (by positivity)) hz.le

theorem polynomial_test (f : ℕ → ℝ≥0) (h : ∀ j, ∀ᶠ z in atTop,
    (f z : ℝ) ≤ 5 / (scale j z : ℝ)) : Negligible f := by
  apply negligible_iff_coe.mpr
  intro j
  have lim : Tendsto (fun z : ℕ ↦ 5 * (1/((z:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [h j] with z hz
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ (z:ℝ))
    (by linarith : (z:ℝ) ≤ (z:ℝ)+1) j) hz (by positivity) (by positivity)).trans ?_
  rw [scale,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_succ]
  apply le_of_eq
  field_simp

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def observed (T : Design) (d : Reader) (j z : ℕ) :=
  loss p T.showBox T.size T.yes T.no T.act d z (length bits T j z)

theorem observed_bound (hk : HKR S w) (se : SingleCPA S w) (T : Design) (j : ℕ) :
    ∀ᶠ z in atTop, ∀ d : Reader,
      |observed p T d j z - score (rows p) full (labels p) d z| ≤ 2 / (scale j z : ℝ) := by
  obtain ⟨ε,he,all⟩ :=
    sampled_transfer p T.showBox T.size T.yes T.no hk se T.time T.yes_time T.no_time
  filter_upwards [he.eventually_le_inv_polynomial (scale_time j).polynomiallyBounded
    (scale_pos j)] with z hz
  intro d
  refine (all T.act d z _ (length_pos bits T j z)).trans ?_
  refine (add_le_add hz (rate_bound bits T j z)).trans ?_
  rw [← add_div,one_add_one_eq_two]

theorem observed_small (hk : HKR S w) (se : SingleCPA S w)
    (h : Secure (rows p) full (labels p)) (d : Reader) (hd : Fast d)
    (j : ℕ) (T : Design) :
    ∀ᶠ z in atTop, observed p T d j z ≤ 3 / (scale j z : ℝ) := by
  rw [scalar_iff] at h
  filter_upwards [observed_bound p hk se T j, (h d hd).eventually_le_inv_polynomial
    (scale_time j).polynomiallyBounded (scale_pos j)] with z err sm
  have t := (abs_le.mp (err d)).2
  simp only [div_eq_mul_inv] at sm t ⊢
  linarith

theorem scalar_sampled (hk : HKR S w) (se : SingleCPA S w) :
    Secure (rows p) full (labels p) ↔
      ∀ d : Reader, Fast d → ∀ j, ∃ T : Design,
         ∀ᶠ z in atTop, observed p T d j z ≤ 3 / (scale j z : ℝ) := by
  constructor
  · exact fun h d hd j ↦ ⟨base,observed_small p hk se h d hd j base⟩
  · intro cuts
    rw [scalar_iff]
    intro d hd
    apply polynomial_test
    intro j
    obtain ⟨T,hT⟩ := cuts d hd j
    filter_upwards [observed_bound p hk se T j,hT] with z err sm
    have t := (abs_le.mp (err d)).1
    simp only [div_eq_mul_inv] at sm t ⊢
    linarith

end JointRows.Trained.Branches.Campaign
