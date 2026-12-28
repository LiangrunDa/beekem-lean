module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Campaign

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches.Campaign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee
open scoped NNReal

variable {X : Type}

theorem around (μ : PMF X) (f g a b : X → ℝ) (c t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (le : ∀ x, |f x - g x| ≤ 2 * (c * (a x + b x) + t)) :
    |avg μ f - avg μ g| ≤ 2 * (c * (avg μ a + avg μ b) + t) := by
  have w := PMF.abs_tsum_toReal_mul_le μ (f := fun x ↦ f x-g x)
    (fun x _ ↦ within (hf x) (hg x))
  simp only [mul_sub, (avg_integrable μ hf).tsum_sub (avg_integrable μ hg)] at w
  refine w.trans ?_
  have l := avg_integrable μ ha
  have r := avg_integrable μ hb
  have m := (PMF.summable_toReal μ).mul_right t
  have u := avg_integrable μ (fun x ↦ ⟨abs_nonneg _,within (hf x) (hg x)⟩)
  have e : (∑' x, (μ x).toReal * t) = t := by rw [tsum_mul_right,PMF.tsum_toReal,one_mul]
  unfold avg
  rw [← l.tsum_add r, ← tsum_mul_left, ← e,
    ← ((l.add r).mul_left c).tsum_add m, ← tsum_mul_left]
  refine u.tsum_le_tsum ?_ ((((l.add r).mul_left c).add m).mul_left 2)
  intro x
  linarith [mul_le_mul_of_nonneg_left (le x) (ENNReal.toReal_nonneg (a := μ x))]

theorem quadratic {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) : |(x-y)^2 - (x-z)^2| ≤ 2 * |y-z| := by
  rw [sq_sub_sq,abs_mul,sub_sub_sub_cancel_left,abs_sub_comm z y]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (by linarith [within hx hy,within hx hz])) (abs_nonneg _)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (showBox : Bool) (size : ℕ → ℕ) (yes no : Menu)
    (A : Rule size) (d : Reader) (z : ℕ) (x : Row)

def reports (L : ℕ) : PMF (Sheet (size z) (bits z) L) :=
  data (gen p z) (A z x) (labels p) yes no (z,projection showBox z x) (bits z) L

def synthetic {L : ℕ} (t : Sheet (size z) (bits z) L) : ℝ :=
  profit (law p z) (A z x) (expected d z x) (bits z) (fun i ↦ (measures t i).ratio)

def localLoss (L : ℕ) : ℝ :=
  avg (reports p showBox size yes no A z x L) fun t ↦
    (success (trial (labels p) d true (z,full z x)) - synthetic p size A d z x t)^2

def loss (L : ℕ) : ℝ :=
  avg (rows p z) fun y ↦ localLoss p showBox size yes no A d z y L

theorem synthetic_unit {L : ℕ} (t : Sheet (size z) (bits z) L) :
    0 ≤ synthetic p size A d z x t ∧ synthetic p size A d z x t ≤ 1 :=
  profit_range _ _ _ _ (fun _ ↦ trim_range _) (fun _ _ ↦ success_range _)

theorem local_unit (L : ℕ) :
    0 ≤ localLoss p showBox size yes no A d z x L ∧
      localLoss p showBox size yes no A d z x L ≤ 1 := by
  refine ⟨avg_nonneg _ (fun _ ↦ sq_nonneg _),?_⟩
  let m := reports p showBox size yes no A z x L
  refine (mean_le m (g := fun _ ↦ 1) ?_).trans (mean_const m 1).le
  intro t
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (within (success_range (trial (labels p) d true (z,full z x))) (synthetic_unit p size A d z x t)) 2

theorem local_bound {L : ℕ} (hL : 0 < L) :
    |localLoss p showBox size yes no A d z x L - bias (labels p) d (z,full z x)^2| ≤
      2 * ((size z+1:ℝ) * (width (labels p) yes (size z) (z,projection showBox z x)
        + width (labels p) no (size z) (z,projection showBox z x)) + tolerance (size z) (bits z) L) := by
  let m := reports p showBox size yes no A z x L
  let a := (size z+1:ℝ) * (width (labels p) yes (size z) (z,projection showBox z x) +
    width (labels p) no (size z) (z,projection showBox z x))
  let e := fun t : Sheet (size z) (bits z) L ↦ measureError (law p z) (labels p)
    yes no (A z x) (z,projection showBox z x) (bits z) (measures t)
  let r := success (trial (labels p) d true (z,full z x))
  let u := success (trial (labels p) d false (z,full z x))
  let g := synthetic p size A d z x (L := L)
  have h (t : Sheet (size z) (bits z) L) : |(r - g t)^2 - (r-u)^2| ≤ 2 * (a + e t) := by
    refine (quadratic (success_range _) (synthetic_unit p size A d z x t)
      (success_range _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    rw [← fair_law p size A]
    exact measured_control _ _ _ _ _ _ _ _ _ (fun _ _ ↦ success_range _)
  refine (mean_diff m (fun t ↦ (r-g t)^2) ((r-u)^2)).trans ((mean_le m h).trans ?_)
  rw [mean_scale, mean_add, mean_const]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (estimate_error (gen p z) (A z x) (labels p) yes no (z,projection showBox z x)
      (bits z) hL) _) (by norm_num)

theorem loss_bound {L : ℕ} (hL : 0 < L) :
    |loss p showBox size yes no A d z L - score (rows p) full (labels p) d z| ≤
      2 * ((size z+1:ℝ) *
        (avg (rows p z) (fun y ↦ width (labels p) yes (size z) (z,projection showBox z y)) +
         avg (rows p z) (fun y ↦ width (labels p) no (size z) (z,projection showBox z y))) +
        tolerance (size z) (bits z) L) := by
  apply around (rows p z) _ (fun y ↦ bias (labels p) d (z,full z y)^2)
  · exact fun y ↦ local_unit p showBox size yes no A d z y L
  · intro y
    refine ⟨sq_nonneg _,?_⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_bias (labels p) d (z,full z y)) 2
  · exact fun _ ↦ width_range _ _ _ _
  · exact fun _ ↦ width_range _ _ _ _
  · exact fun y ↦ local_bound p showBox size yes no A d z y hL

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem sampled_transfer (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no) :
    ∃ ε, Negligible ε ∧
      ∀ (selector : Rule size) (reader : Reader) (j L : ℕ), 0 < L →
      |loss p showBox size yes no selector reader j L -
        score (rows p) full (labels p) reader j| ≤
        (ε j : ℝ) + (size j + 1 : ℝ) * (4 + bits j/2 : ℝ) / Real.sqrt L := by
  have sec := projected_secure p hk se showBox
  obtain ⟨a,ha,ua⟩ := width_small _ _ _ _ _ (ready p) sec hs hy
  obtain ⟨b,hb,ub⟩ := width_small _ _ _ _ _ (ready p) sec hs hn
  have sz : ComputableInPolyTime (fun j ↦ size j + 1) encUnary encUnary := by fun_prop
  have hd := (ha.add hb).polynomiallyBounded_mul sz.polynomiallyBounded
  refine ⟨_,hd.add hd,fun selector reader j L hL ↦ ?_⟩
  refine (loss_bound p showBox size yes no selector reader j hL).trans ?_
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_succ, NNReal.coe_one]
  linarith [tariff_eq (size j) (bits j) L, mul_le_mul_of_nonneg_left
    (add_le_add (ua j) (ub j)) (by positivity : 0 ≤ (size j+1:ℝ))]

end JointRows.Trained.Branches.Campaign
