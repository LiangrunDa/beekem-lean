module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Trained

@[expose] public section

noncomputable section

namespace JointRows.Trained

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

variable {X : ℕ → Type} (μ : ∀ z, PMF (X z)) (v : ∀ z, X z → W)
    (s : Sample) (t : Train)

def keep (u : ∀ z, X z → W) (z : ℕ) (x : X z × W) := u z x.1

theorem keep_rate (u : ∀ z, X z → W) (d : Reader) (b : Bool) (z : ℕ) :
    rate (loaded μ v t) (keep u) s d b z = rate μ u s d b z := by
  simp only [rate, keep, loaded, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]

theorem keep_score (u : ∀ z, X z → W) (d : Reader) (z : ℕ) :
    score (loaded μ v t) (keep u) s d z = score μ u s d z := by
  rw [score_eq, score_eq]
  simp only [gap, keep_rate]

variable {Y : Type}

def energy (p : PMF Y) (g : Y → ℝ) : ℝ≥0 :=
  ⟨∑' y, (p y).toReal * g y ^ 2,
    tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)⟩

theorem sum_square (p : PMF Y) (g : Y → ℝ) {C : ℝ} (hg : ∀ x, |g x| ≤ C) :
    Summable fun x ↦ (p x).toReal * (g x)^2 := by
  apply PMF.summable_toReal_mul_of_abs_le _ _ (C := C^2)
  intro x _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg x) _

theorem energy_close (p : PMF Y) (h g : Y → ℝ)
    (hh : ∀ x, |h x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |(energy p (fun y ↦ h y - g y) : ℝ) - energy p h| ≤
      3 * (NNReal.sqrt (energy p g) : ℝ) := by
  let r := fun y ↦ (h y - g y)^2 - (h y)^2
  have b (x : Y) : |r x| ≤ 3 * |g x| := by
    have e : r x = (g x - 2*h x) * g x := by dsimp [r]; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have c := abs_sub (g x) (2*h x)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at c
    linarith [hg x, hh x]
  have b3 (x : Y) : |r x| ≤ 3 := (b x).trans (by nlinarith [hg x])
  have br (x : Y) : |h x - g x| ≤ 2 := by linarith [abs_sub (h x) (g x), hh x, hg x]
  have e : (energy p (fun y ↦ h y - g y) : ℝ) - energy p h =
      ∑' y, (p y).toReal * r y := by
    change (∑' y, (p y).toReal * (h y-g y)^2) - (∑' y, (p y).toReal * h y^2) = _
    rw [← (sum_square p _ br).tsum_sub (sum_square p _ hh)]
    exact tsum_congr fun y ↦ (mul_sub _ _ _).symm
  rw [e, Real.coe_sqrt]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
  refine (PMF.sq_tsum_toReal_mul_le p (fun y _ ↦ b3 y)).trans ?_
  change _ ≤ 3^2 * ∑' y, (p y).toReal * g y^2
  rw [← tsum_mul_left]
  refine (sum_square p r b3).tsum_le_tsum ?_ ((sum_square p g hg).mul_left _)
  intro y
  rw [mul_left_comm (3^2)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b y) 2)
    ENNReal.toReal_nonneg

theorem energy_mono (p : PMF Y) {g h : Y → ℝ}
    (le : ∀ y, |g y| ≤ |h y|) (bound : ∀ y, |h y| ≤ 1) : energy p g ≤ energy p h := by
  refine NNReal.coe_le_coe.mp ((sum_square p g (fun y ↦ (le y).trans (bound y))).tsum_le_tsum
    ?_ (sum_square p h bound))
  intro y
  exact mul_le_mul_of_nonneg_left (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le y) 2) ENNReal.toReal_nonneg

def Fits (k : ℕ → ℕ) (f : Menu) (g : ∀ z, X z → ℝ) : Prop :=
  ∀ z x, ∃ i, i ≤ k z ∧ |g z x| ≤ |bias s (atRow f i) (z, v z x)|

theorem fitted (hs : Ready s) (sec : Secure μ v s)
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ g : ∀ z, X z → ℝ, Fits v s k f g →
      ∀ h : ∀ z, X z → ℝ, (∀ z x, |h z x| ≤ 1) →
      ∀ z, |(energy (μ z) (fun y ↦ h z y - g z y) : ℝ) - energy (μ z) (h z)| ≤
        (ε z : ℝ) := by
  obtain ⟨ε,he,hu⟩ := secure_selection μ v s k f hs sec hk hf
  refine ⟨_,(he.sqrt.add he.sqrt).add he.sqrt,?_⟩
  intro g hg h hh z
  choose a ha ag using hg
  have u : energy (μ z) (g z) ≤ ε z :=
    (energy_mono (μ z) (ag z) (fun x ↦ abs_bias _ _ _)).trans (hu a ha z)
  have s1 : ∀ x, |g z x| ≤ 1 := fun x ↦ (ag z x).trans (abs_bias _ _ _)
  refine (energy_close (μ z) (h z) (g z) (hh z) s1).trans ?_
  have le := NNReal.coe_le_coe.mpr (NNReal.sqrt_le_sqrt.mpr u)
  simp only [Pi.add_apply, NNReal.coe_add]
  linarith

open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Bee

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def residual (showBox : Bool) (d : Reader) (g : ℕ → Row × W → ℝ) (z : ℕ) : ℝ≥0 :=
  energy (loaded (rows p) (projection showBox) t z)
    (fun x ↦ bias (labels p) d (z, full z x.1) - g z x)

theorem residual_close (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f) :
    ∃ ε, Negligible ε ∧
      ∀ g : ℕ → Row × W → ℝ,
        Fits (view (projection showBox)) (after (labels p)) k f g →
      ∀ d : Reader, ∀ z,
        |(residual t p showBox d g z : ℝ) - score (rows p) full (labels p) d z| ≤
          (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := fitted _ _ _ (after_ready _ (ready p))
    (secure _ _ _ _ ht (projected_secure p hk se showBox)) k h f hf
  refine ⟨_,he,fun g hg d z ↦ ?_⟩
  rw [← keep_score (rows p) (projection showBox) (labels p) t full d z]
  exact all g hg (fun i x ↦ bias (labels p) d (i, full i x.1))
    (fun _ _ ↦ abs_bias _ _ _) z

theorem scalar_residual (hk : HKR S w) (se : SingleCPA S w) (showBox : Bool)
    (ht : Valid t) (k : ℕ → ℕ) (h : ComputableInPolyTime k encUnary encUnary)
    (f : Menu) (hf : Uniform f)
    (g : Reader → ℕ → Row × W → ℝ)
    (hg : ∀ d, Fits (view (projection showBox)) (after (labels p)) k f (g d)) :
    Secure (rows p) full (labels p) ↔
      ∀ d : Reader, Fast d → Negligible (residual t p showBox d (g d)) := by
  rw [scalar_iff]
  obtain ⟨ε,he,all⟩ := residual_close t p hk se showBox ht k h f hf
  constructor
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all _ (hg d) d z)).2]
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all _ (hg d) d z)).1]

end JointRows.Trained
