import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.Evidence

open Real Finset

noncomputable section

variable {I : Type} [LinearOrder I]

def mark (a b : Bool) : ℝ := if a = b then 1 else -1

def flipAt (i : I) (s : I → Bool) : I → Bool :=
  fun j ↦ if j = i then !(s j) else s j

theorem flip_twice (i : I) (s : I → Bool) : flipAt i (flipAt i s) = s := by
  funext j
  by_cases h : j = i <;> simp [flipAt,h]

def permute (i : I) : Equiv.Perm (I → Bool) :=
  ⟨flipAt i, flipAt i, flip_twice i, flip_twice i⟩

def Causal (g : (I → Bool) → I → Bool) : Prop :=
  ∀ (i j : I), j ≤ i → ∀ s, g (flipAt i s) j = g s j

def bet (a : ℝ) (s v : I → Bool) (i : I) : ℝ :=
  1 + a * mark (s i) (v i)

variable [Fintype I]

def score (s v : I → Bool) : ℝ := ∑ i, mark (s i) (v i)

def capital (a : ℝ) (s v : I → Bool) : ℝ := ∏ i, bet a s v i

theorem sum_bet (a : ℝ) {g : (I → Bool) → I → Bool} (hg : Causal g) (t : Finset I) :
    (∑ s : I → Bool, ∏ j ∈ t, bet a s (g s) j) = Fintype.card (I → Bool) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with h|h
    · simp [h]
    let i := t.max' h
    have hi : i ∈ t := t.max'_mem h
    let f (s : I → Bool) := ∏ j ∈ t, bet a s (g s) j
    have pair (s : I → Bool) :
        f s + f (permute i s) = 2 * ∏ j ∈ t.erase i, bet a s (g s) j := by
      have lower :
          (∏ j ∈ t.erase i, bet a (flipAt i s) (g (flipAt i s)) j)
          = ∏ j ∈ t.erase i, bet a s (g s) j := by
        refine prod_congr rfl fun j hj ↦ ?_
        obtain ⟨hne,mem⟩ := mem_erase.mp hj
        simp only [bet, hg i j (t.le_max' j mem) s]
        simp [flipAt, hne]
      have top : bet a s (g s) i + bet a (flipAt i s) (g (flipAt i s)) i = 2 := by
        simp only [bet, hg i i le_rfl s, flipAt, ite_true]
        cases s i <;> cases g s i <;> simp [mark] <;> ring
      change (∏ j ∈ t, bet a s (g s) j) +
        (∏ j ∈ t, bet a (flipAt i s) (g (flipAt i s)) j) = _
      rw [← mul_prod_erase _ _ hi, ← mul_prod_erase t (bet a (flipAt i s) _) hi,
        lower, ← add_mul, top]
    have k := sum_congr (s₁ := univ) rfl (fun s _ ↦ pair s)
    rw [sum_add_distrib, Equiv.sum_comp (permute i) f, ← mul_sum, ih _ (erase_ssubset hi)] at k
    unfold f at k
    linarith

variable {R : Type} [Fintype R]

def wealth (w : R → ℝ) (a : ℝ) (g : R → (I → Bool) → I → Bool) (s : I → Bool) : ℝ :=
  ∑ r, w r * capital a s (g r s)

theorem fair (w : R → ℝ) (a : ℝ) {g : R → (I → Bool) → I → Bool}
    (hg : ∀ r, Causal (g r)) (hw : ∑ r, w r = 1) :
    (∑ s, wealth w a g s) = Fintype.card (I → Bool) := by
  simp only [wealth,capital]
  rw [sum_comm]
  simp only [← mul_sum, sum_bet a (hg _), ← sum_mul, hw, one_mul]

def alpha (a : ℝ) : ℝ := (log (1 + a) - log (1 - a)) / 2

def beta (a : ℝ) : ℝ := (log (1 + a) + log (1 - a)) / 2

theorem alpha_lower {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) : a ≤ alpha a := by
  have p : 0 < 1 - a := by linarith
  have q : 0 < 1 + a := by linarith
  have t : 0 ≤ 2*a / (1-a) := div_nonneg (by linarith) p.le
  have h := le_log_one_add_of_nonneg t
  have c : 0 < 2*a / (1-a) + 2 := by linarith
  have hl : 2 * (2*a / (1-a)) / (2*a/(1-a)+2) = 2*a := by
    rw [div_eq_iff c.ne']
    field_simp
    ring
  have hr : 1 + 2*a/(1-a) = (1+a)/(1-a) := by field_simp; ring
  rw [hl, hr, log_div q.ne' p.ne'] at h
  unfold alpha
  linarith

theorem beta_lower {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) : -(a^2) ≤ beta a := by
  have p : 0 < 1 - a := by linarith
  have q : 0 < 1 + a := by linarith
  have r : 0 < (1+a)*(1-a) := mul_pos q p
  have m : 1/2 ≤ (1+a)*(1-a) := by nlinarith
  have d : ((1+a)*(1-a))⁻¹ ≤ 1+2*a^2 := by
    rw [inv_le_iff_one_le_mul₀ r]
    nlinarith [mul_le_mul_of_nonneg_right m (sq_nonneg a)]
  have t := one_sub_inv_le_log_of_pos r
  rw [log_mul q.ne' p.ne'] at t
  unfold beta
  linarith

omit [LinearOrder I] [Fintype I] in
theorem bet_pos {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) (s v : I → Bool) (i : I) :
    0 < bet a s v i := by
  unfold bet mark
  split <;> linarith

omit [LinearOrder I] in
theorem capital_log {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) (s v : I → Bool) :
    log (capital a s v) = alpha a * score s v + Fintype.card I * beta a := by
  unfold capital score
  rw [log_prod fun i _ ↦ (bet_pos lo hi s v i).ne', mul_sum]
  have k (i : I) : log (bet a s v i) = alpha a * mark (s i) (v i) + beta a := by
    simp only [bet,alpha,beta,mark]
    split
    · rw [mul_one]
      ring
    rw [mul_neg_one, ← sub_eq_add_neg]
    ring
  simp_rw [k]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

def distance (u v : I → Bool) : ℕ := #{i | u i ≠ v i}

omit [LinearOrder I] in
theorem fit (s u v : I → Bool) :
    score s u - 2 * (distance u v : ℝ) ≤ score s v := by
  have k (i : I) : mark (s i) (u i) - 2 * (if u i ≠ v i then 1 else 0 : ℝ)
      ≤ mark (s i) (v i) := by
    cases s i <;> cases u i <;> cases v i <;> norm_num [mark]
  have h := sum_le_sum (s := univ) fun i _ ↦ k i
  rw [sum_sub_distrib, ← mul_sum, sum_boole] at h
  exact h

omit [LinearOrder I] in
theorem capital_pos {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) (s v : I → Bool) :
    0 < capital a s v := prod_pos fun i _ ↦ bet_pos lo hi _ _ i

omit [LinearOrder I] in
theorem route_lower {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (s u v : I → Bool) (d : ℝ) (hd : (distance u v : ℝ) ≤ d) :
    exp (alpha a * (score s u - 2*d) - Fintype.card I * a^2) ≤ capital a s v := by
  rw [← le_log_iff_exp_le (capital_pos lo hi s v), capital_log lo hi]
  have p := mul_le_mul_of_nonneg_left
    (show score s u - 2*d ≤ score s v by linarith [fit s u v])
    (lo.trans (alpha_lower lo hi))
  have q := mul_le_mul_of_nonneg_left (beta_lower lo hi)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith

omit [LinearOrder I] in
theorem mass_lower {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (g : R → (I → Bool) → I → Bool)
    (s u : I → Bool) (d : ℝ) (S : Finset R)
    (hd : ∀ r ∈ S, (distance u (g r s) : ℝ) ≤ d) :
    (∑ r ∈ S, w r) * exp (alpha a * (score s u - 2*d) - Fintype.card I * a^2)
      ≤ wealth w a g s := by
  unfold wealth
  rw [sum_mul]
  refine (sum_le_sum (s := S) (g := fun r ↦ w r * capital a s (g r s)) ?_).trans ?_
  · exact fun r hr ↦ mul_le_mul_of_nonneg_left (route_lower lo hi s u _ d (hd r hr)) (hw r)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦
    mul_nonneg (hw r) (capital_pos lo hi s _).le

omit [LinearOrder I] in
theorem mass_bound {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (g : R → (I → Bool) → I → Bool)
    (s u : I → Bool) (d : ℝ) (S : Finset R)
    (hd : ∀ r ∈ S, (distance u (g r s) : ℝ) ≤ d) (hp : 0 < ∑ r ∈ S, w r) :
    alpha a * (score s u - 2*d) ≤
      Fintype.card I * a^2 + log (wealth w a g s) - log (∑ r ∈ S, w r) := by
  have q := mass_lower lo hi w hw g s u d S hd
  have k := log_le_log (mul_pos hp (exp_pos _)) q
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at k
  linarith

def complement (v : I → Bool) : I → Bool := fun i ↦ !(v i)

def reverse (g : R → (I → Bool) → I → Bool) (r : R) (s : I → Bool) : I → Bool :=
  complement (g r s)

omit [Fintype R] [Fintype I] in
theorem reverse_causal {g : R → (I → Bool) → I → Bool} (hg : ∀ r, Causal (g r)) :
    ∀ r, Causal (reverse g r) := by
  intro r i j h s
  simp [reverse,complement,hg r i j h s]

omit [LinearOrder I] in
theorem complement_score (s v : I → Bool) : score s (complement v) = -score s v := by
  unfold score
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [complement]
  cases s i <;> cases v i <;> simp [mark]

omit [LinearOrder I] in
theorem complement_distance (u v : I → Bool) :
    distance (complement u) (complement v) = distance u v := by
  simp [complement,distance]

def both (w : R → ℝ) (a : ℝ) (g : R → (I → Bool) → I → Bool) (s : I → Bool) : ℝ :=
  1 + wealth w a g s + wealth w a (reverse g) s

omit [LinearOrder I] in
theorem wealth_nonneg {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (g : R → (I → Bool) → I → Bool) (s : I → Bool) :
    0 ≤ wealth w a g s :=
  sum_nonneg fun r _ ↦ mul_nonneg (hw r) (capital_pos lo hi s _).le

theorem fair_both (w : R → ℝ) (a : ℝ) {g : R → (I → Bool) → I → Bool}
    (hg : ∀ r, Causal (g r)) (hw : ∑ r, w r = 1) :
    (∑ s, both w a g s) = 3 * Fintype.card (I → Bool) := by
  unfold both
  rw [sum_add_distrib,sum_add_distrib,fair w a hg hw,fair w a (reverse_causal hg) hw]
  simp
  ring

omit [LinearOrder I] in
theorem actual {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (g : R → (I → Bool) → I → Bool)
    (s u : I → Bool) (d : ℝ) (S : Finset R)
    (hd : ∀ r ∈ S, (distance u (g r s) : ℝ) ≤ d) (hp : 0 < ∑ r ∈ S, w r) :
    alpha a * (|score s u| - 2*d) ≤
      Fintype.card I * a^2 + log (both w a g s) - log (∑ r ∈ S, w r) := by
  have p := wealth_nonneg lo hi w hw g s
  have q := wealth_nonneg lo hi w hw (reverse g) s
  rcases le_total 0 (score s u) with h|h
  · rw [abs_of_nonneg h]
    have z := mass_lower lo hi w hw g s u d S hd
    have t := log_le_log (mul_pos hp (exp_pos _)) (z.trans
      (show wealth w a g s ≤ both w a g s by unfold both; linarith))
    rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at t
    linarith
  rw [abs_of_nonpos h, ← complement_score]
  have hr : ∀ r ∈ S, (distance (complement u) (reverse g r s) : ℝ) ≤ d := by
    intro r h
    rw [reverse,complement_distance]
    exact hd r h
  have z := mass_lower lo hi w hw (reverse g) s (complement u) d S hr
  have t := log_le_log (mul_pos hp (exp_pos _)) (z.trans
    (show wealth w a (reverse g) s ≤ both w a g s by unfold both; linarith))
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at t
  linarith

omit [LinearOrder I] in
theorem bound_wealth {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (g : R → (I → Bool) → I → Bool) (s : I → Bool) :
    wealth w a g s ≤ 2 ^ Fintype.card I := by
  have single (r : R) : capital a s (g r s) ≤ 2 ^ Fintype.card I := by
    have p : capital a s (g r s) ≤ ∏ _i : I, (2:ℝ) := by
      refine prod_le_prod₀ (fun i _ ↦ (bet_pos lo hi s (g r s) i).le) fun i _ ↦ ?_
      unfold bet mark
      split <;> linarith
    simpa using p
  have h := sum_le_sum (s := univ) fun r _ ↦ mul_le_mul_of_nonneg_left (single r) (hw r)
  rw [← sum_mul,hn,one_mul] at h
  exact h

omit [LinearOrder I] in
theorem bound_both {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (g : R → (I → Bool) → I → Bool) (s : I → Bool) :
    (1 ≤ both w a g s) ∧ both w a g s ≤ 2 ^ (Fintype.card I+2) := by
  unfold both
  constructor
  · linarith [wealth_nonneg lo hi w hw g s,wealth_nonneg lo hi w hw (reverse g) s]
  rw [pow_add]
  have one : (1:ℝ) ≤ 2 ^ Fintype.card I := one_le_pow₀ (by norm_num)
  linarith [bound_wealth lo hi w hw hn g s,bound_wealth lo hi w hw hn (reverse g) s]

theorem bracket {x : ℝ} {n : ℕ} (lo : 1 ≤ x) (hi : x ≤ 2^n) :
    ∃ k ≤ n, x ≤ 2^k ∧ 2^k ≤ 2*x := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,hi,?_⟩
    rw [pow_zero]
    linarith
  | succ n ih =>
    by_cases h : x ≤ 2^n
    · obtain ⟨k,hk,p⟩ := ih h
      exact ⟨k,hk.trans (Nat.le_succ _),p⟩
    refine ⟨n+1,le_rfl,hi,?_⟩
    rw [pow_succ]
    linarith

theorem ideal (w : R → ℝ) (a : ℝ) {g : R → (I → Bool) → I → Bool}
    (hg : ∀ r, Causal (g r)) (hn : ∑ r, w r = 1)
    (L : (I → Bool) → ℕ) (hL : ∀ s, 2^(L s) ≤ 2*both w a g s) :
    (∑ s, (L s:ℝ)) ≤ 6*Fintype.card (I → Bool) := by
  have h (s : I → Bool) : (L s:ℝ) ≤ 2 * both w a g s := by
    refine le_trans ?_ (hL s)
    exact_mod_cast (Nat.lt_two_pow_self (n := L s)).le
  have k := sum_le_sum (s := univ) fun s _ ↦ h s
  rw [← mul_sum, fair_both w a hg hn] at k
  linarith

omit [LinearOrder I] in
theorem real (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (g : R → (I → Bool) → I → Bool)
    {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (s u : I → Bool) (d : ℝ) (S : Finset R)
    (hd : ∀ r ∈ S, (distance u (g r s) : ℝ) ≤ d) (hp : 0 < ∑ r ∈ S, w r)
    (L : ℕ) (hL : both w a g s ≤ 2^L) :
    a * |score s u| ≤
      2*a*d + Fintype.card I * a^2 + L * log 2 - log (∑ r ∈ S, w r) := by
  have p := wealth_nonneg lo hi w hw g s
  have q := wealth_nonneg lo hi w hw (reverse g) s
  have hl := log_le_log (show 0 < both w a g s by unfold both; linarith) hL
  rw [log_pow] at hl
  have cost : 0 ≤ Fintype.card I * a^2 + L * log 2 - log (∑ r ∈ S, w r) := by
    have hsum : ∑ r ∈ S, w r ≤ 1 := by
      rw [← hn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ hw r
    have hz : log (∑ r ∈ S, w r) ≤ 0 := log_nonpos hp.le hsum
    have t : 0 ≤ (L : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) (sq_nonneg a)]
  rcases le_total (|score s u|) (2*d) with h|h
  · linarith [mul_le_mul_of_nonneg_left h lo]
  have k := mul_le_mul_of_nonneg_right (alpha_lower lo hi) (sub_nonneg.mpr h)
  linarith [actual lo hi w hw g s u d S hd hp]

abbrev Word (b : ℕ) := Fin b → Bool

def uniform (b : ℕ) (_ : Word b) : ℝ := ((Fintype.card (Word b)) : ℝ)⁻¹

theorem uniform_sum (b : ℕ) : ∑ r : Word b, uniform b r = 1 := by
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem uniform_pos (b : ℕ) (r : Word b) : 0 < uniform b r :=
  inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

def fixed {b : ℕ} (v : Word b → I → Bool) (r : Word b) (_ : I → Bool) : I → Bool := v r

omit [Fintype I] in
theorem fixed_causal {b : ℕ} (v : Word b → I → Bool) (r : Word b) :
    Causal (fixed v r) := fun _ _ _ _ ↦ rfl

omit [LinearOrder I] in
theorem hidden {b : ℕ} (v : Word b → I → Bool)
    {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (s : I → Bool) (r : Word b)
    (L : ℕ) (hL : both (uniform b) a (fixed v) s ≤ 2^L) :
    a * |score s (v r)| ≤
      Fintype.card I * a^2 + L * log 2 + b * log 2 := by
  have hd : ∀ r' ∈ ({r} : Finset (Word b)), (distance (v r) (fixed v r' s) : ℝ) ≤ 0 := by
    intro r' hr
    obtain rfl := mem_singleton.mp hr
    simp [distance,fixed]
  have hp : 0 < ∑ r' ∈ ({r} : Finset (Word b)), uniform b r' := by
    rw [sum_singleton]
    exact uniform_pos _ _
  have t := real (uniform b) (fun u ↦ (uniform_pos b u).le) (uniform_sum b) (fixed v)
    lo hi s (v r) 0 _ hd hp L hL
  rw [sum_singleton,uniform,log_inv] at t
  have c : Fintype.card (Word b) = 2^b := by
    simp [Word]
  rw [c,Nat.cast_pow,Nat.cast_ofNat,log_pow] at t
  linarith

omit [LinearOrder I] in
theorem hidden_mean {Ω : Type} [Fintype Ω] {b : ℕ}
    (v : Ω → Word b → I → Bool) (s : Ω → I → Bool) (r : Ω → Word b)
    {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (L : Ω → ℕ) (hL : ∀ x, both (uniform b) a (fixed (v x)) (s x) ≤ 2^(L x))
    {C : ℝ} (budget : (∑ x, (L x:ℝ)) ≤ C * Fintype.card Ω) :
    a * |∑ x, score (s x) (v x (r x))| ≤
      Fintype.card Ω * (Fintype.card I * a^2 + (C + b) * log 2) := by
  have t := sum_le_sum (s := univ) fun x _ ↦ hidden (v x) lo hi (s x) (r x) (L x) (hL x)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,sum_const,card_univ,nsmul_eq_mul] at t
  have c := mul_le_mul_of_nonneg_right budget (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) lo).trans ?_
  linarith

def weight (a : ℝ) : ℝ := (1-a)/(1+a)

theorem weight_log {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) :
    log (weight a) = -2*alpha a := by
  have p : 0 < 1 - a := by linarith
  have q : 0 < 1 + a := by linarith
  rw [weight,log_div p.ne' q.ne',alpha]
  ring

theorem weight_pos {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) : 0 < weight a :=
  div_pos (by linarith) (by linarith)

def overlap (w : R → ℝ) (a : ℝ) (g : R → (I → Bool) → I → Bool)
    (s u : I → Bool) : ℝ :=
  ∑ r, w r * weight a ^ distance u (g r s)

omit [LinearOrder I] in
theorem overlap_pos {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (g : R → (I → Bool) → I → Bool) (s u : I → Bool) :
    0 < overlap w a g s u := by
  have p : 0 < ∑ r, w r := hn.symm ▸ zero_lt_one
  have e : ∃ r ∈ (univ : Finset R), 0 < w r := by
    by_contra h
    exact (not_le_of_gt p) (sum_nonpos fun i hi ↦ not_lt.mp (fun t ↦ h ⟨i,hi,t⟩))
  obtain ⟨r,hr,pr⟩ := e
  refine sum_pos' (fun i _ ↦ mul_nonneg (hw i) (pow_pos (weight_pos lo hi) _).le)
    ⟨r,hr,mul_pos pr (pow_pos (weight_pos lo hi) _)⟩

omit [LinearOrder I] in
theorem both_route {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2) (s u v : I → Bool) :
    (weight a ^ distance u v) *
        exp (alpha a * |score s u| - Fintype.card I * a^2)
      ≤ capital a s v + capital a s (complement v) := by
  have ee : weight a ^ distance u v =
      exp ((distance u v : ℝ) * (-2 * alpha a)) := by
    rw [← weight_log lo hi,← log_pow,exp_log (pow_pos (weight_pos lo hi) _)]
  rw [ee,← exp_add]
  rcases le_total 0 (score s u) with h|h
  · rw [abs_of_nonneg h]
    apply le_add_of_le_of_nonneg _ (capital_pos lo hi s (complement v)).le
    convert route_lower lo hi s u v _ le_rfl using 2
    ring
  rw [abs_of_nonpos h,← complement_score]
  apply le_add_of_nonneg_of_le (capital_pos lo hi s v).le
  have cf := route_lower lo hi s (complement u) (complement v) _ le_rfl
  rw [complement_distance] at cf
  convert cf using 2
  ring

omit [LinearOrder I] in
theorem overlap_lower {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (g : R → (I → Bool) → I → Bool)
    (s u : I → Bool) :
    overlap w a g s u * exp (alpha a * |score s u| - Fintype.card I * a^2)
      ≤ both w a g s := by
  have p := sum_le_sum (s := univ) fun r _ ↦
    mul_le_mul_of_nonneg_left (both_route lo hi s u (g r s)) (hw r)
  simp only [mul_add, ← mul_assoc] at p
  rw [← sum_mul,sum_add_distrib] at p
  unfold overlap both wealth reverse
  linarith

omit [LinearOrder I] in
theorem overlap_bound {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1/2)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hn : ∑ r, w r = 1)
    (g : R → (I → Bool) → I → Bool) (s u : I → Bool)
    (L : ℕ) (hL : both w a g s ≤ 2^L) :
    a * |score s u| ≤
      Fintype.card I * a^2 + L * log 2 - log (overlap w a g s u) := by
  have z := (overlap_lower lo hi w hw g s u).trans hL
  have p := overlap_pos lo hi w hw hn g s u
  have t := log_le_log (mul_pos p (exp_pos _)) z
  rw [log_mul p.ne' (exp_pos _).ne', log_exp,log_pow] at t
  linarith [mul_le_mul_of_nonneg_right (alpha_lower lo hi) (abs_nonneg (score s u))]

end

end BeeKEM.Evidence
