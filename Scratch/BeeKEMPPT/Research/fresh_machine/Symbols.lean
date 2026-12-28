module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Dyadic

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

def direction (a b : ProbComp Bool) : ProbComp Bool :=
  same (ProbComp.sampleDyadicCoin 1 1) fun i ↦ if i then a else b

def agreement (a b : ProbComp Bool) : ProbComp Bool :=
  same (direction a b) (fun _ ↦ direction a b)

theorem direction_mean (a b : ProbComp Bool) :
    mean (direction a b) = success a - success b := by
  rw [direction,mean,same_rate]
  simp only [Bool.false_eq_true,ite_false,ite_true,PMF.toReal_false_eq_one_sub,
    JointRows.Trained.fair,success]
  ring

theorem agreement_mean (a b : ProbComp Bool) :
    mean (agreement a b) = (success a - success b)^2 := by
  rw [agreement,same_mean,direction_mean,sq]

theorem mass_range {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ (a-b)^2 ∧ (a-b)^2 ≤ 1 := by
  refine ⟨sq_nonneg _,?_⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (within ha hb) 2

def grid (bits : ℕ → ℕ) (j z : ℕ) := 2 * (bits z + 1) * scale j z

theorem grid_time {bits : ℕ → ℕ} (ht : ComputableInPolyTime bits encUnary encUnary)
    (j : ℕ) : ComputableInPolyTime (grid bits j) encUnary encUnary :=
  unary_mul' (unary_mul' (.const 2) (unary_add' ht (.const 1))) (scale_time j)

theorem grid_error (bits : ℕ → ℕ) (j z : ℕ) :
    2 * ((bits z:ℝ) / dyadicSize (grid bits j z)) ≤ 1 / (scale j z:ℝ) := by
  have ht : 0 < (scale j z:ℝ) := Nat.cast_pos.mpr (scale_pos j z)
  have hd : 0 < (dyadicSize (grid bits j z):ℝ) := Nat.cast_pos.mpr (dyadicSize_pos _)
  rw [← mul_div_assoc,div_le_div_iff₀ hd ht,one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (scale j z) (Nat.mul_le_mul_left 2
    (Nat.le_succ (bits z)))).trans (lt_dyadicSize (grid bits j z)).le

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (T : Design) (d : Reader) (j z : ℕ) (x : Row)

abbrev Board (bits : ℕ → ℕ) (T : Design) (j z : ℕ) :=
  Sheet (T.size z) (bits z) (length bits T j z)

def surrogate (t : Board bits T j z) : ProbComp Bool := do
  let y ← gen p z
  run (T.act z x y) (fun i ↦ (measures t i).ratio) (grid bits j z)
    (finish d z x y) (bits z) []

def contrast (t : Board bits T j z) : ProbComp Bool :=
  agreement (trial (labels p) d true (z,full z x)) (surrogate p T d j z x t)

theorem surrogate_error (t : Board bits T j z) :
    |success (surrogate p T d j z x t) - synthetic p T.size T.act d z x t| ≤
      (bits z : ℝ) / dyadicSize (grid bits j z) := by
  rw [success,surrogate,ProbComp.eval_bind,PMF.bind_apply_toReal_tsum]
  exact avg_distance (law p z)
    (fun y ↦ success (run (T.act z x y) (fun i ↦ (measures t i).ratio) (grid bits j z)
      (finish d z x y) (bits z) []))
    (fun y ↦ value (T.act z x y) (fun i ↦ (measures t i).ratio)
      (expected d z x y) (bits z) [])
    (fun _ ↦ success_range _) (fun _ ↦
      value_range _ _ _ (fun _ ↦ trim_range _) (fun _ ↦ success_range _) _ _)
    (fun _ ↦ run_error _ _ _ _ (fun _ ↦ trim_range _) _ _)

theorem contrast_error (t : Board bits T j z) :
    |mean (contrast p T d j z x t) -
      (success (trial (labels p) d true (z,full z x)) - synthetic p T.size T.act d z x t)^2| ≤
      1 / (scale j z:ℝ) := by
  rw [contrast,agreement_mean]
  exact (quadratic (success_range _) (success_range _) (synthetic_unit _ _ _ _ _ _ _)).trans
    ((mul_le_mul_of_nonneg_left (surrogate_error p T d j z x t) (by norm_num)).trans
      (grid_error bits j z))

def training : PMF (Board bits T j z) :=
  reports p T.showBox T.size T.yes T.no T.act z x (length bits T j z)

def recorded := avg (training p T j z x) (fun t ↦ mean (contrast p T d j z x t))

def sign := avg (rows p z) (recorded p T d j z)

theorem contrast_range (t : Board bits T j z) :
    0 ≤ mean (contrast p T d j z x t) ∧ mean (contrast p T d j z x t) ≤ 1 := by
  rw [contrast,agreement_mean]
  exact mass_range (success_range _) (success_range _)

theorem recorded_range :
    0 ≤ recorded p T d j z x ∧ recorded p T d j z x ≤ 1 := by
  have h := contrast_range p T d j z x
  exact ⟨avg_nonneg _ fun t ↦ (h t).1,
    PMF.tsum_toReal_mul_le_of_support _ (avg_integrable _ h) fun t _ ↦ (h t).2⟩

theorem recorded_error :
    |recorded p T d j z x -
      localLoss p T.showBox T.size T.yes T.no T.act d z x (length bits T j z)| ≤
      1/(scale j z:ℝ) :=
  avg_distance (training p T j z x) _ _
    (contrast_range p T d j z x)
    (fun t ↦ mass_range (success_range _) (synthetic_unit _ _ _ _ _ _ t))
    (contrast_error p T d j z x)

theorem sign_error : |sign p T d j z - observed p T d j z| ≤ 1 / (scale j z:ℝ) :=
  avg_distance (rows p z) _ _ (recorded_range p T d j z)
    (fun _ ↦ local_unit _ _ _ _ _ _ _ _ _ _) (recorded_error p T d j z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem sign_bound (hk : HKR S w) (se : SingleCPA S w) :
    ∀ᶠ n in atTop, ∀ reader : Reader,
      |sign p T reader j n - score (rows p) full (labels p) reader n| ≤ 3 / (scale j n:ℝ) := by
  filter_upwards [observed_bound p hk se T j] with n h
  intro reader
  refine (abs_sub_le _ (observed p T reader j n) _).trans
    ((add_le_add (sign_error p T reader j n) (h reader)).trans ?_)
  rw [← add_div,show (1 : ℝ) + 2 = 3 by norm_num]

theorem scalar_symbols (hk : HKR S w) (se : SingleCPA S w) :
    Secure (rows p) full (labels p) ↔
      ∀ reader : Reader, Fast reader → ∀ degree, ∃ design : Design,
        ∀ᶠ n in atTop, sign p design reader degree n ≤ 4/(scale degree n : ℝ) := by
  rw [scalar_iff]
  constructor
  · intro h reader hd degree
    refine ⟨base,?_⟩
    filter_upwards [sign_bound p base degree hk se, (h reader hd).eventually_le_inv_polynomial
      (scale_time degree).polynomiallyBounded (scale_pos degree)] with n e l
    have a := (abs_le.mp (e reader)).2
    simp only [div_eq_mul_inv] at a l ⊢
    linarith
  · intro h reader hd
    apply polynomial_test
    intro degree
    obtain ⟨design,s⟩ := h reader hd (degree+1)
    filter_upwards [sign_bound p design (degree+1) hk se, s, eventually_ge_atTop 1] with n e l hn
    have a := (abs_le.mp (e reader)).1
    have bound : (score (rows p) full (labels p) reader n:ℝ) ≤ 7 / (scale (degree+1) n:ℝ) := by
      simp only [div_eq_mul_inv] at a l ⊢
      linarith
    refine bound.trans ?_
    have b : scale (degree + 1) n = scale degree n * (n+1) := by unfold scale; rw [pow_succ]
    have hp : 0 < (scale degree n:ℝ) := Nat.cast_pos.mpr (scale_pos degree n)
    rw [b,Nat.cast_mul,Nat.cast_succ,div_le_div_iff₀ (by positivity) hp]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

end JointRows.Trained.Branches.Campaign
