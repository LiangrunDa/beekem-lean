module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Branches

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair)
open Bee
open scoped NNReal

variable {X : Type}

theorem budget (μ : PMF X) (g a b : X → ℝ) (c : ℝ)
    (hg : ∀ x, |g x| ≤ 1) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (le : ∀ x, |g x| ≤ c * (a x+b x)) :
    (energy μ g : ℝ) ≤ c * (avg μ a + avg μ b) := by
  have l := avg_integrable μ ha
  have r := avg_integrable μ hb
  have u := (l.add r).mul_left c
  unfold avg
  rw [← l.tsum_add r, ← tsum_mul_left]
  refine (sum_square μ g hg).tsum_le_tsum ?_ u
  intro x
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using (sq_le (abs_nonneg _) (hg x)).trans (le x))
    ENNReal.toReal_nonneg

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (showBox : Bool) (size : ℕ → ℕ) (yes no : Menu)

abbrev Rule (size : ℕ → ℕ) := ∀ z, Row → W × W → W → Idx (size z)

def finish (d : Reader) (z : ℕ) (x : Row) (y : W × W) (u : W) :=
  d ((z, full z x),pair y.1 u)

def law (z : ℕ) := ProbComp.eval (gen p z)

def expected (d : Reader) (z : ℕ) (x : Row) (y : W × W) (u : W) :=
  success (finish d z x y u)

def packed (A : Rule size) (d : Reader) (z : ℕ) (x : Row) : ℝ :=
  profit (law p z) (A z x) (expected d z x) (bits z)
    (tilt (law p z) (labels p) yes no (A z x) (z,projection showBox z x) (bits z))

theorem fair_law (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :
    profit (law p z) (A z x) (expected d z x) (bits z) fair =
      success (trial (labels p) d false (z,full z x)) := by
  unfold profit expected avg law
  simp only [fair_sample, List.nil_append]
  unfold success
  simp only [finish, trial, labels, ProbComp.eval_bind, Bool.false_eq_true, ite_false,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply_toReal_tsum]

def delta (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :=
  packed p showBox size yes no A d z x - success (trial (labels p) d false (z,full z x))

def remainder (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :=
  success (trial (labels p) d true (z,full z x)) - packed p showBox size yes no A d z x

theorem correction (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :
    remainder p showBox size yes no A d z x = bias (labels p) d (z,full z x) -
      delta p showBox size yes no A d z x := by
  unfold remainder delta
  change _ = (success _ - success _) - _
  ring

theorem delta_unit (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :
    |delta p showBox size yes no A d z x| ≤ 1 :=
  within (profit_range _ _ _ _ (tilt_range _ _ _ _ _ _ _) (fun _ _ ↦ success_range _))
    (success_range _)

theorem delta_bound (A : Rule size) (d : Reader) (z : ℕ) (x : Row) :
    |delta p showBox size yes no A d z x| ≤ (size z+1 : ℝ) *
      (width (labels p) yes (size z) (z,projection showBox z x) +
       width (labels p) no (size z) (z,projection showBox z x)) := by
  rw [delta, ← fair_law p size A]
  exact tilted_control _ _ _ _ _ _ _ _ (fun _ _ ↦ success_range _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem conditional_near (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no) :
    ∃ ε, Negligible ε ∧ ∀ (A : Rule size) (d : Reader) (z : ℕ),
      energy (rows p z) (delta p showBox size yes no A d z) ≤ ε z := by
  have sec := projected_secure p hk se showBox
  obtain ⟨a,ha,ua⟩ := width_small _ _ _ _ _ (ready p) sec hs hy
  obtain ⟨b,hb,ub⟩ := width_small _ _ _ _ _ (ready p) sec hs hn
  have sz : ComputableInPolyTime (fun z ↦ size z + 1) encUnary encUnary := by fun_prop
  refine ⟨_,(ha.add hb).polynomiallyBounded_mul sz.polynomiallyBounded,?_⟩
  intro A d z
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_natCast, Pi.add_apply, NNReal.coe_add, Nat.cast_succ]
  refine (budget (rows p z) _ _ _ _ (delta_unit p showBox size yes no A d z)
    (fun _ ↦ width_range _ _ _ _) (fun _ ↦ width_range _ _ _ _)
    (delta_bound p showBox size yes no A d z)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (ua z) (ub z)) (by positivity)

theorem conditional_transfer (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no) :
    ∃ ε, Negligible ε ∧ ∀ (A : Rule size) (d : Reader) (z : ℕ),
      |(energy (rows p z) (remainder p showBox size yes no A d z) : ℝ) -
        score (rows p) full (labels p) d z| ≤ (ε z : ℝ) := by
  obtain ⟨ε,he,all⟩ := conditional_near p showBox size yes no hk se hs hy hn
  refine ⟨_,(he.sqrt.add he.sqrt).add he.sqrt,?_⟩
  intro A d z
  have h := energy_close (rows p z) (fun x ↦ bias (labels p) d (z,full z x))
    (delta p showBox size yes no A d z)
    (fun _ ↦ abs_bias _ _ _) (delta_unit p showBox size yes no A d z)
  rw [funext (correction p showBox size yes no A d z)]
  refine h.trans ?_
  have le := NNReal.coe_le_coe.mpr (NNReal.sqrt_le_sqrt.mpr (all A d z))
  simp only [Pi.add_apply, NNReal.coe_add]
  linarith

theorem scalar_conditional (hk : HKR S w) (se : SingleCPA S w)
    (hs : ComputableInPolyTime size encUnary encUnary) (hy : Uniform yes) (hn : Uniform no)
    (A : Reader → Rule size) :
    Secure (rows p) full (labels p) ↔
      ∀ d : Reader, Fast d → Negligible
        (fun z ↦ energy (rows p z) (remainder p showBox size yes no (A d) d z)) := by
  rw [scalar_iff]
  obtain ⟨ε,he,all⟩ := conditional_transfer p showBox size yes no hk se hs hy hn
  constructor
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all (A d) d z)).2]
  · intro sec d hd
    refine negligible_of_le ((sec d hd).add he) fun z ↦ ?_
    apply NNReal.coe_le_coe.mp
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [(abs_le.mp (all (A d) d z)).1]

end JointRows.Trained.Branches
