module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Schedule

@[expose] public section

noncomputable section

namespace JointRows.Trained.Branches.Campaign

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

def coin (B : ℕ) (p : ℝ) : ProbComp Bool :=
  ProbComp.sampleDyadicCoin B ⌊p * (dyadicSize B : ℝ)⌋₊

theorem coin_error (B : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    |success (coin B p) - p| ≤ 1 / (dyadicSize B : ℝ) := by
  have ht : 0 < (dyadicSize B : ℝ) := Nat.cast_pos.mpr (dyadicSize_pos B)
  have h : 0 ≤ p * (dyadicSize B : ℝ) := mul_nonneg hp.1 ht.le
  have u := Nat.floor_le h
  have l := Nat.lt_floor_add_one (p * (dyadicSize B : ℝ))
  have m : ⌊p * (dyadicSize B : ℝ)⌋₊ ≤ dyadicSize B :=
    Nat.cast_le.mp (u.trans (mul_le_of_le_one_left ht.le hp.2))
  rw [success,coin, ProbComp.eval_sampleDyadicCoin_true_toReal, min_eq_right m]
  have idiv (x : ℝ) : x / (dyadicSize B:ℝ) - p =
      (x - p * dyadicSize B) / (dyadicSize B:ℝ) := by rw [sub_div,mul_div_cancel_right₀ _ ht.ne']
  rw [idiv, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) ht.le

theorem avg_distance {X : Type} (μ : PMF X) (f g : X → ℝ) {e : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (h : ∀ x, |f x - g x| ≤ e) : |avg μ f - avg μ g| ≤ e := by
  have w := PMF.abs_tsum_toReal_mul_le μ (f := fun x ↦ f x-g x)
    (fun x _ ↦ within (hf x) (hg x))
  simp only [mul_sub,(avg_integrable μ hf).tsum_sub (avg_integrable μ hg)] at w
  exact w.trans (PMF.tsum_toReal_mul_le_of_support μ
    (avg_integrable μ fun x ↦ ⟨abs_nonneg _,within (hf x) (hg x)⟩) fun x _ ↦ h x)

theorem variation {p q a b c d e : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (l : |a-c| ≤ e) (r : |b-d| ≤ e) :
    |p*a+(1-p)*b - (q*c+(1-q)*d)| ≤ |p-q| + e := by
  have hv : p*a+(1-p)*b - (q*c+(1-q)*d) =
      (p-q)*(c-d) + (p*(a-c) + (1-p)*(b-d)) := by ring
  rw [hv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (within hc hd)
  · rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]
    linarith [mul_le_mul_of_nonneg_left l hp.1,
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hp.2)]

variable {k : ℕ} (pick : W → Idx k) (r : Idx k → ℝ) (B : ℕ)

def run (g : W → ProbComp Bool) : ℕ → W → ProbComp Bool
  | 0, h => g h
  | n+1, h => do
    let b ← coin B (r (pick h))
    run g n (h ++ [b])

theorem run_value (g : W → ProbComp Bool) (n : ℕ) (h : W) :
    success (run pick r B g n h) =
      value pick (fun i ↦ success (coin B (r i))) (fun y ↦ success (g y)) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [value, ← ih, ← ih]
    unfold success
    rw [run,ProbComp.eval_bind,PMF.bind_apply_toReal_tsum,tsum_bool,
      PMF.toReal_false_eq_one_sub]
    ring

theorem run_error (g : W → ProbComp Bool) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (n : ℕ) (h : W) :
    |success (run pick r B g n h) - value pick r (fun y ↦ success (g y)) n h| ≤
      (n:ℝ) / (dyadicSize B : ℝ) := by
  simp only [run_value]
  induction n generalizing h with
  | zero => simp [value]
  | succ n ih =>
    rw [value,value]
    refine (variation (success_range _) (value_range pick r _ hr (fun _ ↦ success_range _) n _)
      (value_range pick r _ hr (fun _ ↦ success_range _) n _) (ih _) (ih _)).trans ?_
    rw [Nat.cast_succ,add_div,add_comm]
    exact add_le_add_right (coin_error B (hr _)) _

end JointRows.Trained.Branches.Campaign
