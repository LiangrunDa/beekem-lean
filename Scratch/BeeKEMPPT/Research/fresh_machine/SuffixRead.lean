module

public import Scratch.BeeKEMPPT.Research.fresh_machine.Suffix

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

variable {K : Type} [Fintype K]

theorem canonical_prefix (n : ℕ) (S : Potential) {i : ℕ} (hi : i ≤ n) :
    levelMean (conditional n S) i = levelMean S n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega),← level_shift]
    apply le_antisymm
    · exact level_order _ _ _ fun p hp ↦ (fair_split n S p (by omega)).symm.le
    · exact level_order _ _ _ fun p hp ↦ (fair_split n S p (by omega)).le

def Oriented (n i : ℕ) (S F : Potential) (ε : ℝ) : Prop :=
  ∀ p : Path, p.length = i →
    ε * conditional n S (true::p) ≤ conditional n F (true::p) ∧
    ε * conditional n S (false::p) ≤ -conditional n F (false::p)

theorem pulse_lower {n i : ℕ} {S F : Potential} {ε : ℝ} (hi : i < n)
    (h : Oriented n i S F ε) : ε * levelMean S n ≤ levelMean (pulse n F) i := by
  rw [← canonical_prefix n S hi.le,← level_scale]
  refine level_order _ _ _ fun p hp ↦ ?_
  rw [fair_split n S p (by omega),pulse]
  linarith [(h p hp).1,(h p hp).2]

def tilt (n : ℕ) (R : K → Potential) (a : Path → K → ℝ) (p : Path) :=
  ∑ k, a p k * pulse n (R k) p

def normCharge (a : Path → K → ℝ) (p : Path) := ∑ k, (a p k)^2

def remainder (n : ℕ) (F : Potential) (R : K → Potential) (a : Path → K → ℝ) (p : Path) :=
  pulse n F p - tilt n R a p

theorem tilt_price (n : ℕ) (R : K → Potential) (a : Path → K → ℝ) (t : ℝ) (p : Path) :
    2*t*tilt n R a p ≤ pulsePower n R p + t^2*normCharge a p := by
  unfold tilt pulsePower normCharge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (pulse n (R k) p - t*a p k)]

theorem pulse_price {n i : ℕ} (S F : Potential) (R : K → Potential)
    (a : Path → K → ℝ) {t ε : ℝ} (ht : 0 ≤ t) (hi : i < n) (h : Oriented n i S F ε) :
    2*t*(ε*levelMean S n) ≤ levelMean (pulsePower n R) i +
        t^2*levelMean (normCharge a) i + 2*t*levelMean (remainder n F R a) i := by
  refine (mul_le_mul_of_nonneg_left (pulse_lower hi h) (by positivity : 0 ≤ 2*t)).trans ?_
  rw [← level_scale,← level_scale (normCharge a),← level_scale (remainder n F R a),
    ← level_addition,← level_addition]
  refine level_order _ _ _ fun p _ ↦ ?_
  rw [remainder]
  linarith [tilt_price n R a t p]

theorem suffix_read (n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : ℕ → K → Potential) (a : ℕ → Path → K → ℝ) {t ε b : ℝ} (ht : 0 ≤ t)
    (h : ∀ i < n, Oriented n i S (F i) ε)
    (budget : ∑ i ∈ range n, levelMean (pulsePower n (R i)) i ≤ b) :
    (n:ℝ)*(2*t*(ε*levelMean S n)) ≤ b +
      t^2*(∑ i ∈ range n, levelMean (normCharge (a i)) i) +
      2*t*(∑ i ∈ range n, levelMean (remainder n (F i) (R i) (a i)) i) := by
  have z := sum_le_sum (s := range n) fun i hi ↦
    pulse_price S (F i) (R i) (a i) ht (mem_range.mp hi) (h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at z
  linarith

theorem activation_read (n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : ℕ → K → Potential) (a : ℕ → Path → K → ℝ) {t ε b : ℝ} (ht : 0 ≤ t)
    (h : ∀ i < n, Oriented n i S (F i) ε)
    (mono : ∀ i < n, ∀ k, ∀ q : Path, q.length = n →
      0 ≤ R i k q ∧ R i k q ≤ R (i+1) k q)
    (endcost : ∀ q : Path, q.length = n →
      (∀ k, R n k q ∈ Set.Icc (0:ℝ) 1) ∧ (∑ k, R n k q) ≤ b) :
    (n:ℝ)*(2*t*(ε*levelMean S n)) ≤ b +
      t^2*(∑ i ∈ range n, levelMean (normCharge (a i)) i) +
      2*t*(∑ i ∈ range n, levelMean (remainder n (F i) (R i) (a i)) i) := by
  refine suffix_read n S F R a ht h (spent n R mono ?_)
  intro q hq
  obtain ⟨nn,hb⟩ := endcost q hq
  exact le_trans (sum_le_sum fun k _ ↦ by nlinarith [(nn k).1,(nn k).2]) hb

end
end BeeKEM.GateFlow
