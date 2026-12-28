module

public import Scratch.BeeKEMPPT.Research.fresh_machine.SuffixRead
public import Scratch.BeeKEMPPT.Research.fresh_machine.GateBias

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {K : Type} [Fintype K]

theorem halfway_gap (x y : ℝ) :
    xlog x + xlog y - 2*xlog ((x+y)/2) = (x+y)*log 2 - cost x y := by
  rw [div_eq_mul_one_div,xlog_mul]
  have z : xlog (1/2) = -(1/2)*log 2 := by rw [xlog,one_div,log_inv]; ring
  rw [z,cost]
  ring

theorem advice_cell {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ∈ Set.Icc (-1:ℝ) 1) (t : ℝ) :
    t*(a*((y-x)/2)) ≤
      (xlog x+xlog y)/2 - xlog ((x+y)/2) + (t^2/2)*((x+y)/2) := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · simp [show x=0 by linarith,show y=0 by linarith]
  let p := x/(x+y)
  let q := y/(x+y)
  have pp : 0 ≤ p := div_nonneg hx h.le
  have qp : 0 ≤ q := div_nonneg hy h.le
  have hp : p+q=1 := by unfold p q; rw [← add_div,div_self h.ne']
  have d : (q-p)*(x+y) = y-x := by
    unfold p q
    rw [sub_mul,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
  have e : cost x y = (x+y)*binEntropy p := by
    rw [← cost_weighted,show 1-p=q by linarith]
    unfold p q
    rw [div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
  have g : (q-p)^2 ≤ 2*(log 2-binEntropy p) := by
    nlinarith [binary_shortfall pp qp hp,congrArg (fun z : ℝ ↦ z^2) hp]
  have u : 0 ≤ 1-a^2 := by nlinarith [ha.1,ha.2]
  have l : 2*t*a*(q-p) ≤ 2*(log 2-binEntropy p)+t^2 := by
    nlinarith [sq_nonneg (q-p-t*a),mul_nonneg (sq_nonneg t) u]
  have b := mul_le_mul_of_nonneg_right l h.le
  have r := halfway_gap x y
  rw [e] at r
  linarith [congrArg (fun z : ℝ ↦ t*a*z) d]

theorem uniform_code [Nonempty K] (x : K → ℝ)
    (nn : ∀ k, 0 ≤ x k) (total : ∑ k, x k = 1) :
    -log (Fintype.card K) ≤ ∑ k, xlog (x k) := by
  have p : (0:ℝ) < Fintype.card K := by positivity
  have a := sum_le_sum (s := univ) fun k _ ↦
    gibbs (nn k) (show (0:ℝ) < 1/Fintype.card K by positivity)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,total,one_mul,sum_const,card_univ,
    nsmul_eq_mul,one_div,log_inv,mul_inv_cancel₀ p.ne'] at a
  linarith

def Simplex (n : ℕ) (R : K → Potential) : Prop :=
  ∀ q : Path, q.length = n → (∀ k, 0 ≤ R k q) ∧ ∑ k, R k q = 1

theorem suffix_total (f : K → Potential) (i : ℕ) (p : Path) :
    suffix (fun q ↦ ∑ k, f k q) i p = ∑ k, suffix (f k) i p := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    simp only [suffix,ih,← sum_add_distrib,div_eq_mul_inv,← sum_mul]

theorem posterior {n : ℕ} {R : K → Potential} (r : Simplex n R)
    {p : Path} (hp : p.length ≤ n) :
    (∀ k, 0 ≤ conditional n (R k) p) ∧ ∑ k, conditional n (R k) p = 1 := by
  refine ⟨fun k ↦ conditional_nonneg hp (fun q hq ↦ (r q hq).1 k),?_⟩
  unfold conditional
  rw [← suffix_total,← suffix_const 1 (n-p.length) p]
  exact le_antisymm
    (suffix_order _ _ _ _ fun q hq ↦ (r q (by omega)).2.le)
    (suffix_order _ _ _ _ fun q hq ↦ (r q (by omega)).2.ge)

def revelation (n : ℕ) (R : K → Potential) (p : Path) :=
  ∑ k, xlog (conditional n (R k) p)

theorem revelation_nonpos {n : ℕ} {R : K → Potential} (r : Simplex n R)
    {p : Path} (hp : p.length ≤ n) : revelation n R p ≤ 0 := by
  obtain ⟨nn,total⟩ := posterior r hp
  refine sum_nonpos fun k _ ↦ ?_
  have a := (single_le_sum (f := fun j ↦ conditional n (R j) p)
    (fun j _ ↦ nn j) (mem_univ k)).trans_eq total
  exact mul_nonpos_of_nonneg_of_nonpos (nn k) (log_nonpos (nn k) a)

theorem advice_step {n : ℕ} {R : K → Potential} (r : Simplex n R)
    (a : Path → K → ℝ) (t : ℝ) {p : Path} (hp : p.length < n)
    (ha : ∀ k, a p k ∈ Set.Icc (-1:ℝ) 1) :
    t*tilt n R a p + revelation n R p ≤
      (revelation n R (false::p) + revelation n R (true::p))/2 + t^2/2 := by
  have l := sum_le_sum (s := univ) fun k _ ↦ advice_cell
    ((posterior r (show (false::p).length ≤ n from hp)).1 k)
    ((posterior r (show (true::p).length ≤ n from hp)).1 k) (ha k) t
  simp_rw [← fair_split n _ p hp] at l
  have q := (posterior r hp.le).2
  simp only [sum_add_distrib,sum_sub_distrib,div_eq_mul_inv,← sum_mul,← mul_sum] at l
  unfold tilt revelation pulse
  simp only [div_eq_mul_inv]
  linarith [congrArg (fun z : ℝ ↦ (t^2/2)*z) q]

theorem advice_bound [Nonempty K] {n : ℕ} {R : K → Potential} (r : Simplex n R)
    (a : ℕ → Path → K → ℝ) (t : ℝ)
    (ha : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, a i p k ∈ Set.Icc (-1:ℝ) 1) :
    t*(∑ i ∈ range n, levelMean (tilt n R (a i)) i) ≤
      log (Fintype.card K) + n*(t^2/2) := by
  let v := fun i ↦ levelMean (revelation n R) i
  have step (i : ℕ) (hi : i ∈ range n) :
      t*levelMean (tilt n R (a i)) i ≤ v (i+1)-v i + t^2/2 := by
    have l := mem_range.mp hi
    have z := level_order _ _ i (fun p hp ↦ advice_step r (a i) t
      (show p.length < n by omega) (ha i l p hp))
    rw [level_addition,level_scale,level_addition,level_shift] at z
    have h : levelMean (fun _ ↦ t^2/2) i = t^2/2 := suffix_const _ _ _
    unfold v
    linarith
  have s := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul] at s
  have h : -log (Fintype.card K) ≤ v 0 := by
    obtain ⟨b,d⟩ := posterior r (p := []) (by simp)
    exact uniform_code _ b d
  have u : v n ≤ 0 := by
    have e := level_order (revelation n R) (fun _ ↦ 0) n (fun p hp ↦ revelation_nonpos r hp.le)
    simpa only [v,levelMean,suffix_const] using e
  linarith

theorem advice_read [Nonempty K] (n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : K → Potential) (a : ℕ → Path → K → ℝ) {t ε : ℝ} (ht : 0 ≤ t)
    (h : ∀ i < n, Oriented n i S (F i) ε) (r : Simplex n R)
    (ha : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, a i p k ∈ Set.Icc (-1:ℝ) 1) :
    (n:ℝ)*t*(ε*levelMean S n) ≤ log (Fintype.card K) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (remainder n (F i) R (a i)) i) := by
  have step (i : ℕ) (hi : i ∈ range n) :
      ε*levelMean S n ≤ levelMean (tilt n R (a i)) i +
        levelMean (remainder n (F i) R (a i)) i := by
    rw [← level_addition]
    refine (pulse_lower (mem_range.mp hi) (h i (mem_range.mp hi))).trans ?_
    exact level_order _ _ i fun p _ ↦ by rw [remainder]; exact le_of_eq (by ring)
  have s := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at s
  linarith [advice_bound r a t ha,mul_le_mul_of_nonneg_left s ht]

abbrev FirstWrites (b n : ℕ) := Fin b → Option (Fin n × Bool)

theorem first_price (b n : ℕ) :
    log (Fintype.card (FirstWrites b n)) = b * log ((n:ℝ)*2+1) := by
  simp only [FirstWrites,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,log_pow]

theorem first_read (b n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : FirstWrites b n → Potential) (a : ℕ → Path → FirstWrites b n → ℝ) {t ε : ℝ}
    (ht : 0 ≤ t) (h : ∀ i < n, Oriented n i S (F i) ε) (r : Simplex n R)
    (ha : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, a i p k ∈ Set.Icc (-1:ℝ) 1) :
    (n:ℝ)*t*(ε*levelMean S n) ≤ b * log ((n:ℝ)*2+1) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (remainder n (F i) R (a i)) i) := by
  rw [← first_price]
  exact advice_read n S F R a ht h r ha

end
end BeeKEM.GateFlow
