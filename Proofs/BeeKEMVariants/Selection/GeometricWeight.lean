module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BeeKEM.Selection

noncomputable section

def vote (a p X : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => X/2 + (1-(a+p)/2) * vote a p X n

def paid (a b c X Y mass V : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => V/2 - mass*(vote a b X n + vote a c Y n)/4 +
      (1-(2*a+b+c)/4) * paid a b c X Y mass V n

variable (a b c X Y p Z : ℝ)

theorem transport_weight (d : ℝ) (n : ℕ) :
    4 * paid a b c X Y (d*p/2) (d*Z/2) n =
      d * (8 * paid a b c X Y (p/4) (Z/4) n) := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    rw [paid, paid]
    linear_combination (1-(2*a+b+c)/4) * ih

theorem transport (n : ℕ) :
    4 * paid a b c X Y (a*p/2) (a*Z/2) n =
      a * (8 * paid a b c X Y (p/4) (Z/4) n) :=
  transport_weight a b c X Y p Z a n

theorem adjacent (n : ℕ) :
    2*a*vote a b X n - 2*a*vote a c Y n =
      4*paid a b c X Y (a*b/2) (a*X/2) n -
      4*paid a b c X Y (a*c/2) (a*Y/2) n := by
  induction n with
  | zero => simp [vote, paid]
  | succ n ih =>
    rw [vote, vote, paid, paid]
    linear_combination (1-(2*a+b+c)/4) * ih

theorem base (n : ℕ) :
    2*a*vote a a X n = (1-(1-a)^n)*X := by
  induction n with
  | zero => simp [vote]
  | succ n ih =>
    rw [vote, pow_succ]
    linear_combination (1-a) * ih

theorem tail_estimate (ha' : a ≤ 1) (n : ℕ) :
    a * (1-a)^n ≤ 1 / ((n : ℝ)+1) := by
  have aux : (1+(n : ℝ)*a) * (1-a)^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right
        (show (1+((n : ℝ)+1)*a)*(1-a) ≤ 1+(n : ℝ)*a by
          nlinarith [show 0 ≤ ((n : ℝ)+1)*a^2 by positivity])
        (pow_nonneg (sub_nonneg.mpr ha') n)
      linarith
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  have h := mul_le_mul_of_nonneg_right ha' (pow_nonneg (sub_nonneg.mpr ha') n)
  linarith

theorem base_error (ha' : a ≤ 1) (hX : |X| ≤ a) (n : ℕ) :
    |X - 2*a*vote a a X n| ≤ 1 / ((n : ℝ)+1) := by
  rw [base, show X - (1-(1-a)^n)*X = X * (1-a)^n by ring, abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha') n)]
  exact (mul_le_mul_of_nonneg_right hX (pow_nonneg (sub_nonneg.mpr ha') n)).trans
    (tail_estimate a ha' n)

section Slope

def gain (a b : ℝ) (n : ℕ) := 2*a*vote a b 1 n

theorem factor (n : ℕ) : 2*a*vote a b X n = gain a b n * X := by
  unfold gain
  induction n with
  | zero => simp [vote]
  | succ n ih =>
    simp only [vote]
    linear_combination (1-(a+b)/2) * ih

theorem gain_succ (n : ℕ) :
    gain a b (n+1) = a + (1-(a+b)/2) * gain a b n := by
  unfold gain
  rw [vote]
  ring

def sensitivity (a b c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => gain a b n / 2 + (1-(a+c)/2) * sensitivity a b c n

theorem sensitivity_eq (n : ℕ) :
    gain a c n - gain a b n = sensitivity a b c n * (b-c) := by
  induction n with
  | zero => simp [gain, vote, sensitivity]
  | succ n ih =>
    rw [gain_succ, gain_succ, sensitivity]
    linear_combination (1-(a+c)/2) * ih

theorem gain_bounds (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    0 ≤ gain a b n ∧ gain a b n ≤ 2 ∧ (a+b)*gain a b n ≤ 2*a := by
  have h : 0 ≤ 1-(a+b)/2 := by linarith
  induction n with
  | zero =>
    simp [gain, vote]
    linarith
  | succ n ih =>
    obtain ⟨h0,h2,hbnd⟩ := ih
    rw [gain_succ]
    exact ⟨add_nonneg ha (mul_nonneg h h0),
      by linarith [mul_le_mul_of_nonneg_left h2 h],
      by linarith [mul_le_mul_of_nonneg_left hbnd h]⟩

theorem sensitivity_bounds (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc' : c ≤ 1) (n : ℕ) :
    0 ≤ sensitivity a b c n ∧ (a+c)*sensitivity a b c n ≤ gain a b n := by
  have h : 0 ≤ 1-(a+c)/2 := by linarith
  induction n with
  | zero => simp [gain, vote, sensitivity]
  | succ n ih =>
    obtain ⟨h0, hbnd⟩ := ih
    obtain ⟨hpos, -, hmon⟩ := gain_bounds a b ha ha' hb hb' n
    rw [sensitivity, gain_succ]
    exact ⟨add_nonneg (by positivity) (mul_nonneg h h0),
      by linarith [mul_le_mul_of_nonneg_left hbnd h]⟩

private theorem slope_ordered (ha : 0 ≤ a) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hY : |Y| ≤ c) (n : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 2 ∧ |B| ≤ 1/2 ∧ A*b ≤ 2*a ∧ |B| ≤ A ∧
      2*a*vote a b X n - 2*a*vote a c Y n = A*(X-Y)+B*(b-c) := by
  have hb := hc.trans hcb
  obtain ⟨h0,h2,hbnd⟩ := gain_bounds a b ha ha' hb hb' n
  obtain ⟨hp,hq⟩ := sensitivity_bounds a b c ha ha' hb hb' (hcb.trans hb') n
  have ht : |-(sensitivity a b c n * Y)| ≤ c * sensitivity a b c n := by
    rw [abs_neg, abs_mul, abs_of_nonneg hp, mul_comm c]
    exact mul_le_mul_of_nonneg_left hY hp
  refine ⟨gain a b n, -(sensitivity a b c n * Y), h0, h2, ht.trans ?_,
    by linarith [mul_nonneg ha h0], ht.trans (by linarith [mul_nonneg ha hp]), ?_⟩
  · by_cases h : a+c = 0
    · rw [show c = 0 by linarith, zero_mul]
      linarith
    have hpos : 0 < a+c := lt_of_le_of_ne (add_nonneg ha hc) (Ne.symm h)
    have hg : (a+c)*gain a b n ≤ 2*a := by
      linarith [mul_le_mul_of_nonneg_right hcb h0]
    have hu : 2*c*gain a b n ≤ a+c := by
      apply le_of_mul_le_mul_left _ hpos
      linarith [mul_le_mul_of_nonneg_left hg hc, sq_nonneg (a-c)]
    apply le_of_mul_le_mul_left _ hpos
    linarith [mul_le_mul_of_nonneg_left hq hc]
  · rw [factor, factor]
    linear_combination -Y * sensitivity_eq a b c n

theorem bounded_slope (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hX : |X| ≤ b) (hY : |Y| ≤ c) (n : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ A ≤ 2 ∧ |B| ≤ 1/2 ∧ A * max b c ≤ 2*a ∧ |B| ≤ A ∧
      2*a*vote a b X n - 2*a*vote a c Y n = A*(X-Y)+B*(b-c) := by
  rcases le_total c b with h | h
  · rw [max_eq_left h]
    exact slope_ordered a b c X Y ha ha' hb' hc h hY n
  · rw [max_eq_right h]
    obtain ⟨A,B,h0,h2,hb',hm,hg,he⟩ := slope_ordered a c b Y X ha ha' hc' hb h hX n
    exact ⟨A,B,h0,h2,hb',hm,hg,by linarith⟩

theorem mass_swap (n : ℕ) : b * gain a b n = a * gain b a n := by
  induction n with
  | zero => simp [gain, vote]
  | succ n ih =>
    rw [gain_succ, gain_succ]
    linear_combination (1-(a+b)/2) * ih

theorem mass_step (ha : 0 ≤ a) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hcb : c ≤ b) (n : ℕ) :
    gain a b n ≤ gain a c n ∧
    c * gain a c n ≤ b * gain a b n ∧
    b * gain a b n - c * gain a c n ≤ 2*(b-c) := by
  have hb := hc.trans hcb
  obtain ⟨_,hu,_⟩ := gain_bounds a b ha ha' hb hb' n
  obtain ⟨hs,ht⟩ := sensitivity_bounds a b c ha ha' hb hb' (hcb.trans hb') n
  have h := sensitivity_eq a b c n
  have he : gain a b n ≤ gain a c n := by
    linarith [mul_nonneg hs (sub_nonneg.mpr hcb)]
  have hl : c*sensitivity a b c n ≤ gain a b n := by
    linarith [mul_nonneg ha hs]
  refine ⟨he, ?_, ?_⟩
  · linarith [congrArg (fun z : ℝ ↦ c*z) h, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hcb)]
  · linarith [mul_le_mul_of_nonneg_left he hc, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hcb)]

theorem one_stop_bound {d : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hca : c ≤ a) (hdb : d ≤ b) (hY : |Y| ≤ d) (n : ℕ) :
    |(gain a b n - gain c d n)*Y| ≤
      if gain c d n ≤ gain a b n then 2*(a-c) else gain a b n*(b-d) := by
  have ha0 := hc.trans hca
  have hd' := hdb.trans hb
  obtain ⟨hdec, hm, _⟩ := mass_step a b d ha0 ha hb hd hdb n
  obtain ⟨_, hm', hu'⟩ := mass_step d a c hd hd' ha hc hca n
  rw [← mass_swap a d, ← mass_swap c d] at hm' hu'
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans ?_
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left hdec hd]
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    linarith

private theorem reference_slope (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hca : c ≤ a) (hX : |X| ≤ b) (n : ℕ) :
    ∃ B : ℝ, |B| ≤ 2 ∧ (gain a b n - gain c b n)*X = B*(a-c) := by
  rcases hca.eq_or_lt with e|lt
  · subst c
    exact ⟨0,by norm_num,by ring⟩
  have delt := sub_pos.mpr lt
  obtain ⟨_,inc,lim⟩ := mass_step b a c hb hb' ha hc hca n
  rw [← mass_swap a b, ← mass_swap c b] at inc lim
  refine ⟨(gain a b n - gain c b n)*X/(a-c),?_,(div_mul_cancel₀ _ delt.ne').symm⟩
  rw [abs_div, abs_of_pos delt, div_le_iff₀ delt, abs_mul]
  refine (mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans ?_
  rw [show |gain a b n - gain c b n| * b = |(gain a b n - gain c b n)*b| by
    rw [abs_mul,abs_of_nonneg hb], abs_of_nonneg (by linarith)]
  linarith

theorem two_rate_slope (d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hX : |X| ≤ b) (hY : |Y| ≤ d) (n : ℕ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ A ≤ 2 ∧ |B| ≤ 2 ∧ |C| ≤ 1/2 ∧ |C| ≤ A ∧
      A * max b d ≤ 2 * min a c ∧
      gain a b n * X - gain c d n * Y = A*(X-Y) + B*(a-c) + C*(b-d) := by
  obtain ⟨A,C,h0,h2,hC,bound,sub,eq⟩ := bounded_slope (min a c) b d X Y (le_min ha hc)
    ((min_le_left ..).trans ha') hb hb' hd hd' hX hY n
  rw [factor, factor] at eq
  rcases le_total c a with l|l
  · obtain ⟨B,hB,dif⟩ := reference_slope a b c X ha' hb hb' hc l hX n
    rw [min_eq_right l] at eq
    exact ⟨A,B,C,h0,h2,hB,hC,sub,bound,by linarith⟩
  · obtain ⟨B,hB,dif⟩ := reference_slope c d a Y hc' hd hd' ha l hY n
    rw [min_eq_left l] at eq
    exact ⟨A,B,C,h0,h2,hB,hC,sub,bound,by linarith⟩

def rebate (a d b X : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => X*(1-gain a b n/2) + (1-(d+b)/2)*rebate a d b X n

theorem rebate_eq (d : ℝ) (n : ℕ) :
    (gain d b n - gain a b n)*X = rebate a d b X n*(d-a) := by
  induction n with
  | zero => simp [gain,vote,rebate]
  | succ n ih =>
    rw [gain_succ, gain_succ, rebate]
    linear_combination (1-(d+b)/2) * ih

theorem rebate_bound (d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hX : |X| ≤ b) (n : ℕ) : |rebate a d b X n| ≤ 2 := by
  induction n with
  | zero => simp [rebate]
  | succ n ih =>
    obtain ⟨h,h',_⟩ := gain_bounds a b ha ha' hb hb' n
    have u : 0 ≤ 1 - gain a b n/2 := by linarith
    have t : 0 ≤ 1-(d+b)/2 := by linarith
    rw [rebate]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg u, abs_of_nonneg t]
    linarith [mul_le_mul_of_nonneg_right hX u,mul_le_mul_of_nonneg_left ih t,mul_nonneg hb h]

def contrast (a b c X Y m V : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a*V - m*(X*gain a b n + Y*gain a c n)/4 +
      (1-(2*a+b+c)/4)*contrast a b c X Y m V n

theorem interval_exact (d : ℝ) (n : ℕ) :
    gain d b n * X - gain a c n * Y =
      rebate a d b X n * (d-a) + contrast a b c X Y b X n - contrast a b c X Y c Y n := by
  have aux : gain a b n * X - gain a c n * Y =
      contrast a b c X Y b X n - contrast a b c X Y c Y n := by
    induction n with
    | zero => simp [gain,vote,contrast]
    | succ n ih =>
      rw [gain_succ,gain_succ,contrast,contrast]
      linear_combination (1-(2*a+b+c)/4) * ih
  linear_combination aux + rebate_eq a b X d n

theorem contrast_bound (m V : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hX : |X| ≤ b) (hY : |Y| ≤ c) (hV : |V| ≤ m) (n : ℕ) :
    |contrast a b c X Y m V n| ≤ 2*m := by
  have hm := (abs_nonneg V).trans hV
  induction n with
  | zero => simp only [contrast,abs_zero]; positivity
  | succ n ih =>
    obtain ⟨ub,ub',_⟩ := gain_bounds a b ha ha' hb hb' n
    obtain ⟨uc,uc',_⟩ := gain_bounds a c ha ha' hc hc' n
    have t : 0 ≤ 1-(2*a+b+c)/4 := by linarith
    have cost : |X*gain a b n + Y*gain a c n| ≤ 2*b+2*c := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ub,abs_of_nonneg uc]
      linarith [mul_le_mul hX ub' ub hb,mul_le_mul hY uc' uc hc]
    rw [contrast]
    refine (abs_add_le ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hm,
      abs_of_nonneg t, abs_of_pos (show (0:ℝ)<4 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hV ha,mul_le_mul_of_nonneg_left cost hm,
      mul_le_mul_of_nonneg_left ih t]

def shift (a d b c X Y : ℝ) (k : Bool) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    (X * (if k then gain a b n else 2 - gain a b n) +
     Y * (if k then gain d c n else 2 - gain d c n))/4 +
     (1-(a+d+b+c)/4)*shift a d b c X Y k n

theorem shift_exact (d : ℝ) (n : ℕ) :
    gain a b n * X - gain d c n * Y =
      gain ((a+d)/2) ((b+c)/2) n * (X-Y) +
      shift a d b c X Y false n * (a-d) - shift a d b c X Y true n * (b-c) := by
  induction n with
  | zero => simp [gain,vote,shift]
  | succ n ih =>
    simp only [gain_succ,shift, Bool.false_eq_true, ↓reduceIte]
    linear_combination (1-(a+d+b+c)/4) * ih

theorem shift_budget (d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hX : |X| ≤ b) (hY : |Y| ≤ c) (n : ℕ) :
    |shift a d b c X Y false n| + |shift a d b c X Y true n| +
        gain ((a+d)/2) ((b+c)/2) n ≤ 2 ∧
    |shift a d b c X Y true n| ≤ gain ((a+d)/2) ((b+c)/2) n := by
  have hq : 0 ≤ 1-(a+d+b+c)/4 := by linarith
  induction n with
  | zero => simp [shift,gain,vote]
  | succ n ih =>
    obtain ⟨ua,va,wa⟩ := gain_bounds a b ha ha' hb hb' n
    obtain ⟨ud,vd,wd⟩ := gain_bounds d c hd hd' hc hc' n
    have aux (k : Bool) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (eu : (if k then gain a b n else 2-gain a b n) = u)
        (ev : (if k then gain d c n else 2-gain d c n) = v) :
        |shift a d b c X Y k (n+1)| ≤ (b*u+c*v)/4 +
          (1-(a+d+b+c)/4)*|shift a d b c X Y k n| := by
      rw [shift,eu,ev]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hq,abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_right hX hu) (mul_le_mul_of_nonneg_right hY hv)
    have one := aux false _ _ (sub_nonneg.mpr va) (sub_nonneg.mpr vd) rfl rfl
    have two := aux true _ _ ua ud rfl rfl
    rw [gain_succ]
    constructor
    · linarith only [one,two,mul_le_mul_of_nonneg_left ih.1 hq]
    · linarith only [two,mul_le_mul_of_nonneg_left ih.2 hq,wa,wd,mul_nonneg ha ua,mul_nonneg hd ud]

def firstWin (a p : ℝ) (n : ℕ) : ℝ := gain p a n / 2

theorem firstWin_value (n : ℕ) :
    (a+p) * firstWin a p n = p * (1-(1-(a+p)/2)^n) := by
  unfold firstWin
  induction n with
  | zero => simp [gain, vote]
  | succ n ih =>
    rw [gain_succ, pow_succ]
    linear_combination (1-(a+p)/2) * ih

theorem shared_entry (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (common : p ≤ 2*a) (n : ℕ) :
    firstWin a p n ≤ 2/3 ∧
    0 ≤ p - a * firstWin a p n / (1 - firstWin a p n) ∧
    p - a * firstWin a p n / (1 - firstWin a p n) ≤ 6 / ((n : ℝ)+1) := by
  have h := firstWin_value a p n
  have hs : 0 ≤ 1-(a+p)/2 := by linarith
  have ht := pow_nonneg hs n
  have le : firstWin a p n ≤ 2/3 := by
    rcases eq_or_lt_of_le (add_nonneg ha hp) with he | hl
    · have h0 : p = 0 := by linarith
      subst p
      simp [firstWin, gain]
      norm_num
    exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg hp ht]) hl
  have pos : 0 < 1 - firstWin a p n := by linarith
  have e : (p - a * firstWin a p n / (1 - firstWin a p n)) * (1 - firstWin a p n)
      = p * (1-(a+p)/2)^n := by
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith
  have h0 := nonneg_of_mul_nonneg_left (e.ge.trans' (mul_nonneg hp ht)) pos
  have htail := tail_estimate ((a+p)/2) (by linarith) n
  refine ⟨le,h0,?_⟩
  rw [show (6:ℝ)/((n:ℝ)+1) = 6*(1/((n:ℝ)+1)) by ring]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr le), mul_nonneg ha ht]

theorem sparse_entry (ha : 0 < a) (ha' : a ≤ 1) (δ : ℝ) (n : ℕ)
    (ok : a - a * firstWin a a n / (1 - firstWin a a n) ≤ δ*a) :
    1-δ ≤ (n:ℝ)*a := by
  have h := firstWin_value a a n
  have le : firstWin a a n ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < a+a by linarith)
    nlinarith [mul_nonneg ha.le (pow_nonneg (show 0 ≤ 1-(a+a)/2 by linarith) n)]
  have high : gain a a n ≤ (n:ℝ)*a := by
    clear ok h le
    induction n with
    | zero => simp [gain, vote]
    | succ n ih =>
      rw [gain_succ, Nat.cast_succ]
      nlinarith [mul_nonneg ha.le (gain_bounds a a ha.le ha' ha.le ha' n).1]
  have low : a * firstWin a a n / (1 - firstWin a a n) ≤ a * gain a a n := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - firstWin a a n)).mpr
    have h0 := mul_nonneg ha.le (gain_bounds a a ha.le ha' ha.le ha' n).1
    have hm := mul_le_mul_of_nonneg_left le h0
    unfold firstWin at *
    linarith
  exact (show 1-δ ≤ gain a a n from le_of_mul_le_mul_left (by linarith) ha).trans high
end Slope

open scoped BigOperators

section Rewind
variable {I J : Type}

def splice (keep : I → Bool) (x y : I → Bool) (i : I) :=
  if keep i then x i else y i

def swapTails (keep : I → Bool) : Equiv.Perm ((I → Bool) × (I → Bool)) :=
  Function.Involutive.toPerm (fun z ↦ (splice keep z.1 z.2, splice keep z.2 z.1)) (by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp [splice] <;> cases keep i <;> rfl)

theorem saved (keep x y z : I → Bool) :
    splice keep (splice keep x y) z = splice keep x z := by
  funext i
  cases h : keep i <;> simp [splice,h]

variable [Fintype I] [DecidableEq I]

def rerun (keep : I → Bool) (test : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  𝔼 y, test (splice keep x y)

theorem swap_expectation (keep : I → Bool) (test f : (I → Bool) → ℝ)
    (past : ∀ x y, f (splice keep x y) = f x) :
    (𝔼 x, rerun keep test x * f x) = 𝔼 x, test x * f x := by
  calc
    _ = 𝔼 x, 𝔼 y, test (splice keep x y) * f x := by
      simp only [rerun, Finset.expect_mul]
    _ = 𝔼 x, 𝔼 _y : I → Bool, test x * f x := by
      rw [← Finset.expect_product', ← Finset.expect_product', Finset.univ_product_univ]
      refine Fintype.expect_equiv (swapTails keep) _ _ fun z ↦ ?_
      change test (splice keep z.1 z.2) * f z.1 =
        test (splice keep z.1 z.2) * f (splice keep z.1 z.2)
      rw [past]
    _ = _ := by simp only [Fintype.expect_const]

variable [Fintype J] [DecidableEq J]

def hit (keep : J → I → Bool) (sel : (I → Bool) → Option J) (j : J) :=
  rerun (keep j) (fun x ↦ if sel x = some j then 1 else 0)

theorem aggregate (keep : J → I → Bool) (sel : (I → Bool) → Option J)
    (F : J → (I → Bool) → ℝ)
    (stable : ∀ j x y, F j (splice (keep j) x y) = F j x) :
    (∑ j, 𝔼 x, hit keep sel j x * F j x) =
      𝔼 x, (sel x).elim 0 (fun j ↦ F j x) := by
  refine Eq.trans (b := ∑ j, 𝔼 x, (if sel x = some j then 1 else 0) * F j x)
    (Finset.sum_congr rfl fun j _ ↦ swap_expectation (keep j) _ _ (stable j)) ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  cases sel x <;> simp

structure Means where
  b : ℝ
  c : ℝ
  X : ℝ
  Y : ℝ

def Means.delta (s : Means) (n : ℕ) (a : ℝ) :=
  2*a*vote a s.b s.X n - 2*a*vote a s.c s.Y n

def Means.resume (s : Means) (n : ℕ) (a : ℝ) :=
  paid a s.b s.c s.X s.Y (s.b/4) (s.X/4) n -
  paid a s.b s.c s.X s.Y (s.c/4) (s.Y/4) n

theorem Means.local_eq (s : Means) (n : ℕ) (a : ℝ) :
    s.delta n a = a * (8 * s.resume n a) := by
  unfold delta resume
  rw [adjacent, transport, transport]
  ring

def checkpoint (k x : I → Bool) := splice k x (fun _ ↦ false)

theorem selected_delta (n : ℕ) (keep : J → I → Bool) (sel : (I → Bool) → Option J)
    (S : J → (I → Bool) → Means) (w : J → (I → Bool) → ℝ) :
    (∑ j, 𝔼 x, w j (checkpoint (keep j) x) *
      (S j (checkpoint (keep j) x)).delta n (hit keep sel j x)) =
    8 * 𝔼 x, (sel x).elim 0 (fun j ↦ w j (checkpoint (keep j) x) *
      (S j (checkpoint (keep j) x)).resume n (hit keep sel j x)) := by
  let F := fun j x ↦ w j (checkpoint (keep j) x) *
    (S j (checkpoint (keep j) x)).resume n (hit keep sel j x)
  have stable (j : J) (x y : I → Bool) :
      F j (splice (keep j) x y) = F j x := by
    simp only [F, checkpoint, hit, rerun, saved]
  change _ = 8 * 𝔼 x, (sel x).elim 0 (fun j ↦ F j x)
  rw [← aggregate keep sel F stable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Means.local_eq]
  dsimp only [F]
  ring

def Means.weighted (s : Means) (n : ℕ) (a d : ℝ) :=
  4 * paid a s.b s.c s.X s.Y (d*s.b/2) (d*s.X/2) n -
  4 * paid a s.b s.c s.X s.Y (d*s.c/2) (d*s.Y/2) n

theorem pool (n : ℕ) (keep : J → I → Bool) (sel : (I → Bool) → Option J)
    (S : J → (I → Bool) → Means) (rho : J → (I → Bool) → ℝ) :
    (∑ j, 𝔼 x, (S j (checkpoint (keep j) x)).weighted n (hit keep sel j x)
      (rerun (keep j) (fun y ↦ if sel y = some j then rho j y else 0) x)) =
    8 * 𝔼 x, (sel x).elim 0 (fun j ↦ rho j x *
      (S j (checkpoint (keep j) x)).resume n (hit keep sel j x)) := by
  let F := fun j x ↦ 8 * (S j (checkpoint (keep j) x)).resume n (hit keep sel j x)
  have stable (j : J) (x y : I → Bool) :
      F j (splice (keep j) x y) = F j x := by
    simp only [F, checkpoint, hit, rerun, saved]
  refine Eq.trans (b := ∑ j, 𝔼 x, (if sel x = some j then rho j x else 0) * F j x) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← swap_expectation (keep j) _ _ (stable j)]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp only [F, Means.weighted, Means.resume, transport_weight, mul_sub]
  rw [← Finset.expect_sum_comm, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  cases sel x <;> simp [F]
  ring

theorem path_step (n : ℕ) (keep : J → I → Bool) (sel : (I → Bool) → Option J)
    (p w F : J → (I → Bool) → ℝ) :
    (∑ j, 𝔼 x, w j (checkpoint (keep j) x) *
        gain (hit keep sel j x) (p j (checkpoint (keep j) x)) n * F j x) =
    2 * 𝔼 x, (sel x).elim 0 (fun j ↦ w j (checkpoint (keep j) x) *
      vote (hit keep sel j x) (p j (checkpoint (keep j) x)) (rerun (keep j) (F j) x) n) := by
  let V := fun j x ↦ w j (checkpoint (keep j) x) *
    vote (hit keep sel j x) (p j (checkpoint (keep j) x)) (rerun (keep j) (F j) x) n
  let A := fun j x ↦ w j (checkpoint (keep j) x) *
    gain (hit keep sel j x) (p j (checkpoint (keep j) x)) n
  have hv (j : J) (x y : I → Bool) : V j (splice (keep j) x y) = V j x := by
    simp only [V, checkpoint, hit, rerun, saved]
  have ha (j : J) (x y : I → Bool) : A j (splice (keep j) x y) = A j x := by
    simp only [A, checkpoint, hit, rerun, saved]
  change (∑ j, 𝔼 x, A j x * F j x) = 2 * 𝔼 x, (sel x).elim 0 (fun j ↦ V j x)
  rw [← aggregate keep sel V hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [fun x ↦ mul_comm (A j x) (F j x)]
  rw [← swap_expectation (keep j) (F j) (A j) (ha j), Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  dsimp only [V, A]
  linear_combination -w j (checkpoint (keep j) x) *
    factor (hit keep sel j x) (p j (checkpoint (keep j) x)) (rerun (keep j) (F j) x) n

end Rewind

def weight {m : ℕ} (A B : ℝ) (k : ℕ) (l : Fin m) := if k ≤ l.val then A else B

theorem block {m : ℕ} (A B : ℝ) (F lhs rhs : ℕ → Fin m → ℝ)
    (skip : ∀ k l, l.val = k → rhs k l = 0) :
    A * (∑ l, F 0 l) - B * (∑ l, F m l) =
    ∑ k ∈ Finset.range m, ∑ l,
      ((weight A B k l * (F k l - lhs k l) -
        weight A B (k+1) l * (F (k+1) l - rhs k l)) +
      weight A B k l * (lhs k l - rhs k l)) := by
  let M (k : ℕ) := ∑ l, weight A B k l * F k l
  have first : M 0 = A * ∑ l, F 0 l := by simp [M, weight, Finset.mul_sum]
  have last : M m = B * ∑ l, F m l := by
    simp [M, weight, Finset.mul_sum, Nat.not_le.mpr (Fin.isLt _)]
  rw [← first, ← last, ← Finset.sum_range_sub' M]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold M
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : l.val = k
  · rw [skip k l h]
    ring
  · have eq : weight A B (k+1) l = weight A B k l := by
      unfold weight
      split_ifs <;> first | rfl | omega
    rw [eq]
    ring

end

section Budget

private theorem series (n : ℕ) :
    31 * (∑ d ∈ Finset.range n, 2^(n-d) * 64^d) ≤ 64^n ∧
    961 * (∑ d ∈ Finset.range n, (n-d) * 2^(n-d) * 64^d) ≤ 32 * 64^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (∑ d ∈ Finset.range n, 2^(n+1-d) * 64^d) =
        2 * ∑ d ∈ Finset.range n, 2^(n-d) * 64^d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have := Finset.mem_range.mp hd
      rw [show n+1-d = (n-d)+1 by omega, pow_succ]
      ring
    have h₂ : (∑ d ∈ Finset.range n, (n+1-d) * 2^(n+1-d) * 64^d) =
        2 * (∑ d ∈ Finset.range n, (n-d) * 2^(n-d) * 64^d) +
        2 * (∑ d ∈ Finset.range n, 2^(n-d) * 64^d) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have := Finset.mem_range.mp hd
      rw [show n+1-d = (n-d)+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h₁, h₂,
      show n+1-n = 1 by omega, pow_one, pow_succ]
    omega

theorem budget (T : ℕ → ℕ) (step : ∀ l, T l ≤ 1 + 12*l*2^l +
    16 * (∑ d ∈ Finset.range l, (l-d)*2^(l-d)*T d)) (h : ℕ) :
    T h ≤ 64^h := by
  induction h using Nat.strong_induction_on with
  | ind l ih =>
    obtain _ | n := l
    · simpa using step 0
    have lead : 1 + 12*(n+1)*2^(n+1) ≤ 25*64^n := by
      have cmp : (n+1)*2^n ≤ 64^n := by
        calc
          _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
          _ = (2*2)^n := (mul_pow _ _ _).symm
          _ ≤ 64^n := Nat.pow_le_pow_left (by decide) _
      rw [pow_succ]
      have pos : 0 < 64^n := by positivity
      linarith
    have rest := Finset.sum_le_sum (s := Finset.range (n+1)) (fun d hd ↦
      Nat.mul_le_mul_left ((n+1-d)*2^(n+1-d)) (ih d (Finset.mem_range.mp hd)))
    have le := (series (n+1)).2
    have est := step (n+1)
    rw [pow_succ (64 : ℕ)] at le ⊢
    omega

theorem normalized_height (q : ℕ) :
    64^(Nat.clog 2 (q+2)+1) ≤ (4*(q+2))^6 := by
  rw [show (64 : ℕ) = 2^6 by decide, ← pow_mul, Nat.mul_comm 6, pow_mul]
  apply Nat.pow_le_pow_left
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < q+2 by omega)
  cases hq : Nat.clog 2 (q+2) with
  | zero =>
    change 2 ≤ 4 * (q+2)
    omega
  | succ n =>
    rw [hq, Nat.pred_succ] at h
    rw [pow_succ, pow_succ]
    omega

end Budget
end BeeKEM.Selection
