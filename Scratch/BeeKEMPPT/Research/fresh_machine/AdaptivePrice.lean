module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Adaptive

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K J X : Type} [Fintype K] [Fintype J]

def mixedPulse (n h : ℕ) (x : Path → K → ℝ) (A : ℕ → Path → Sampling K J X)
    (s : ℕ → Path → X) (i : ℕ) (p : Path) :=
  pulse n (fun w ↦ evaluate (A i p) (x w) h (s i p)) p

def adaptiveError (n h : ℕ) (x : Path → K → ℝ) (A : ℕ → Path → Sampling K J X)
    (s : ℕ → Path → X) (F : ℕ → Potential) (i : ℕ) (p : Path) :=
  pulse n (F i) p - mixedPulse n h x A s i p

theorem adaptive_bound [DecidableEq K] (n h : ℕ)
    (x : Path → K → ℝ) (A : ℕ → Path → Sampling K J X) (s : ℕ → Path → X)
    {B q : ℕ} (hq : 0 < q)
    (hi : ∀ w k, x w k ≤ 1) (lo : ∀ w k, x w k = 0 ∨ 1/(2:ℝ)^B ≤ x w k)
    {t : ℝ} (ht : 0 ≤ t) :
    t*(∑ i ∈ range n, levelMean (mixedPulse n h x A s i) i) ≤
      Fintype.card K * log ((q:ℝ)*B+2) + n*(t^2/2) + t*(n*(h*(2/(q:ℝ)))) := by
  obtain ⟨d,hd⟩ := Classical.skolem.mp (fun w ↦ quantize hq (x w) (hi w) (lo w))
  let a : ℕ → Path → (K → Bucket B q) → ℝ :=
    fun i p y ↦ evaluate (A i p) (unpack y) h (s i p)
  have bounds (i : ℕ) (p : Path) (y : K → Bucket B q) : a i p y ∈ Set.Icc (-1:ℝ) 1 := by
    have b : ∀ k, 0 ≤ unpack y k := fun _ ↦ div_nonneg (numeral_nn _) (by positivity)
    exact abs_le.mp (eval_unit _ _ b _ _)
  have u := advice_bound (slot_simplex d n) a t (fun i _ p _ ↦ bounds i p)
  have step (i : ℕ) (hi' : i ∈ range n) :
      levelMean (mixedPulse n h x A s i) i ≤
        levelMean (tilt n (slotLaw d) (a i)) i + h*(2/(q:ℝ)) := by
    let c := fun _ : Path ↦ (h:ℝ)*(2/(q:ℝ))
    have eq : levelMean c i = h*(2/(q:ℝ)) := suffix_const _ _ _
    rw [← eq,← level_addition]
    refine level_order _ _ _ fun p hp ↦ ?_
    rw [← pulse_symbol]
    exact pulse_close (by rw [hp]; exact mem_range.mp hi')
      (fun w _ ↦ eval_compare (A i p) (hd w) h (s i p))
  have e := sum_le_sum step
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  simp only [Bucket,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,log_pow] at u
  linarith [mul_le_mul_of_nonneg_left e ht]

theorem adaptive_read [DecidableEq K] (n h : ℕ)
    (x : Path → K → ℝ) (A : ℕ → Path → Sampling K J X) (s : ℕ → Path → X)
    {B q : ℕ} (hq : 0 < q)
    (hi : ∀ w k, x w k ≤ 1) (lo : ∀ w k, x w k = 0 ∨ 1/(2:ℝ)^B ≤ x w k)
    {t ε : ℝ} (ht : 0 ≤ t) (S : Potential) (F : ℕ → Potential)
    (score : ∀ i < n, Oriented n i S (F i) ε) :
    n*t*(ε*levelMean S n) ≤
      Fintype.card K * log ((q:ℝ)*B+2) + n*(t^2/2) + t*(n*(h*(2/(q:ℝ)))) +
        t*(∑ i ∈ range n, levelMean (adaptiveError n h x A s F i) i) := by
  have step (i : ℕ) (hmem : i ∈ range n) :
      ε*levelMean S n ≤ levelMean (mixedPulse n h x A s i) i +
        levelMean (adaptiveError n h x A s F i) i := by
    rw [← level_addition]
    refine (pulse_lower (mem_range.mp hmem) (score i (mem_range.mp hmem))).trans ?_
    exact level_order _ _ i fun p _ ↦ by rw [adaptiveError]; exact le_of_eq (by ring)
  have eq := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at eq
  linarith [adaptive_bound n h x A s hq hi lo ht,mul_le_mul_of_nonneg_left eq ht]

end
end BeeKEM.GateFlow
