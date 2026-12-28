import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A binary transcript potential and its terminal estimates. -/

namespace TranscriptPotential

open Finset

noncomputable def V (p c : ℝ) := if p = 0 then 2 else 1 + min 1 (c / p)

theorem weighted (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) : p * V p c = p + min p c := by
  unfold V
  split
  next h => simp [h, min_eq_left hc]
  next h =>
    rw [mul_add, mul_one, mul_min_of_nonneg _ _ hp, mul_one, mul_div_cancel₀ _ h]

theorem message (p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) :
    p * V p c + q * V q c ≤ (p+q) * V (p+q) (2*c) := by
  rw [weighted p c hp hc, weighted q c hq hc, weighted (p+q) (2*c)
    (add_nonneg hp hq) (by positivity), two_mul]
  linarith only [show min p c + min q c ≤ min (p+q) (c+c) from min_add_min_le_min_add_add]

theorem cap (p c : ℝ) (hp : 0 ≤ p) (hs : p ≤ c) : V p c = 2 := by
  unfold V
  split
  · rfl
  next h =>
    have hh : 1 ≤ c / p := (one_le_div (hp.lt_of_ne (Ne.symm h))).mpr hs
    rw [min_eq_left hh]
    norm_num

theorem terminal (p c m : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hm : 1/2 ≤ m) (hb : p * (1-m) ≤ c/2) :
    1 ≤ m * V p c := by
  by_cases h : p ≤ c
  · rw [cap p c hp h]
    linarith
  · have hp' : 0 < p := hc.trans_lt (lt_of_not_ge h)
    apply (mul_le_mul_iff_right₀ hp').mp
    rw [mul_left_comm p m, weighted p c hp hc, min_eq_right (le_of_not_ge h)]
    linarith only [hb, mul_le_mul_of_nonneg_right hm hc]

theorem geometric (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1) (k : ℕ) :
    ((k:ℝ)+1) * x^k * (1-x) ≤ 1 := by
  have ht : (∑ _i ∈ range (k+1), x^k) ≤ ∑ i ∈ range (k+1), x^i :=
    sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hx hX (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at ht
  refine (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hX)).trans ?_
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem singleton (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (k : ℕ) :
    1 ≤ (1 - (1-p/2)^k / 2) * V p (2 / ((k:ℝ)+1)) := by
  have hn : 0 ≤ 1-p/2 := by linarith
  have hu : 1-p/2 ≤ 1 := by linarith
  apply terminal _ _ _ hp (by positivity)
  · linarith only [pow_le_one₀ (n := k) hn hu]
  · have he := geometric _ hn hu k
    rw [div_right_comm, div_self (by norm_num : (2:ℝ) ≠ 0)]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [he]

abbrev Trials (k : ℕ) := Fin k → Bool

variable {k : ℕ}

noncomputable def m (p : ℝ) (x : Trials k) := ∏ i, if x i then p else 1-p
noncomputable def successes (x : Trials k) : ℝ := ∑ i, if x i then 1 else 0

theorem m_nn (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (x : Trials k) :
    0 ≤ m p x := prod_nonneg fun i _ ↦ by split <;> linarith

theorem m_mass (p : ℝ) : (∑ x : Trials k, m p x) = 1 := by
  unfold m
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) ↦ if b then p else 1-p)]
  simp

theorem successes_nn (x : Trials k) : 0 ≤ successes x :=
  sum_nonneg fun _ _ ↦ by split <;> simp

noncomputable def share (p : ℝ) (i : Fin k) : ℝ :=
  ∑ x : Trials k, m p x * ((if x i then 1 else 0) / successes x)

theorem share_eq (p : ℝ) (i j : Fin k) : share p i = share p j := by
  let e := Equiv.swap i j
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro x
  have hm : m p ((e.arrowCongr (Equiv.refl Bool)) x) = m p x :=
    e.symm.prod_comp (fun a ↦ if x a then p else 1-p)
  have hs : successes ((e.arrowCongr (Equiv.refl Bool)) x) = successes x :=
    e.symm.sum_comp (fun a ↦ if x a then (1:ℝ) else 0)
  have hv : (e.arrowCongr (Equiv.refl Bool)) x j = x i := by
    change x (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_right]
  rw [hm, hs, hv]

theorem all_shares (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) :
    (∑ i : Fin k, share p i) ≤ 1 := by
  unfold share
  rw [sum_comm]
  conv_rhs => rw [← m_mass (k := k) p]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  apply mul_le_of_le_one_right (m_nn p hp hP x)
  change successes x / successes x ≤ 1
  rcases (successes_nn x).eq_or_lt with h|h
  · rw [← h]
    simp
  · exact (div_self h.ne').le

theorem reciprocal (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (r : ℕ) :
    p * (∑ x : Trials r, m p x * (1/(1+successes x))) ≤ 1/((r:ℝ)+1) := by
  have hs := all_shares (k := r+1) p hp hP
  simp_rw [show ∀ i : Fin (r+1), share p i = share p (0 : Fin (r+1)) from
    fun i ↦ share_eq p i 0] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hs
  have hv : p * (∑ x : Trials r, m p x * (1/(1+successes x))) =
      share p (0 : Fin (r+1)) := by
    let e := Fin.consEquiv (n := r) (fun _ ↦ Bool)
    let F (x : Trials (r+1)) := m p x * ((if x 0 then 1 else 0) / successes x)
    change _ = ∑ x, F x
    rw [← e.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [F, e, Fin.consEquiv_apply, Fin.cons_zero, m, successes, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true, zero_div, mul_zero,
      sum_const_zero, add_zero, mul_sum, mul_assoc]
  rw [hv, le_div_iff₀ (by positivity), mul_comm]
  exact hs

/-- Averaging the mass retained by grid selection over the extra fresh
trials is sufficient to cancel the terminal potential. -/
theorem block (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (r : ℕ) :
    1 ≤ (∑ x : Trials r, m p x * ((1+successes x)/(1+successes x+1))) *
      V p (2 / ((r:ℝ)+1)) := by
  apply terminal _ _ _ hp (by positivity)
  · calc
      _ = ∑ x : Trials r, m p x * (1/2) := by rw [← sum_mul, m_mass, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        have hx := successes_nn x
        apply mul_le_mul_of_nonneg_left _ (m_nn p hp hP x)
        rw [le_div_iff₀ (by positivity)]
        linarith
  · rw [div_right_comm _ _ (2:ℝ), div_self (by norm_num : (2:ℝ) ≠ 0)]
    refine le_trans ?_ (reciprocal p hp hP r)
    apply mul_le_mul_of_nonneg_left _ hp
    conv_lhs => lhs; rw [← m_mass (k := r) p]
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    have hx := successes_nn x
    rw [← mul_one_sub]
    apply mul_le_mul_of_nonneg_left _ (m_nn p hp hP x)
    have he : 1 - (1+successes x)/(1+successes x+1) = 1/(1+successes x+1) := by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm (1:ℝ) (1+successes x), div_self (by positivity)]
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end TranscriptPotential
