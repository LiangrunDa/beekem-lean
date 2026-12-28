import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BeeKEM.ReceiptTransfer

noncomputable section

def opp (p q : ℝ) : ℝ := if p * q < 0 then min |p| |q| else 0

theorem opp_nonneg (p q : ℝ) : 0 ≤ opp p q := by
  unfold opp
  split
  · exact le_min (abs_nonneg _) (abs_nonneg _)
  · exact le_rfl

theorem decompose (p q : ℝ) :
    |p| + |q| = |p + q| + 2 * opp p q := by
  unfold opp
  rcases lt_trichotomy 0 p with hp | hp | hp <;>
    rcases lt_trichotomy 0 q with hq | hq | hq
  · rw [ite_eq_right (mul_pos hp hq).le.not_gt, abs_of_pos hp, abs_of_pos hq,
      abs_of_pos (add_pos hp hq)]
    ring
  · simp [← hq]
  · rw [ite_eq_left (mul_neg_of_pos_of_neg hp hq), abs_of_pos hp, abs_of_neg hq]
    rcases le_total 0 (p + q) with h|h
    · rw [abs_of_nonneg h, min_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, min_eq_left (by linarith)]
      ring
  · simp [← hp]
  · simp [← hp, ← hq]
  · simp [← hp]
  · rw [ite_eq_left (mul_neg_of_neg_of_pos hp hq), abs_of_neg hp, abs_of_pos hq]
    rcases le_total 0 (p + q) with h|h
    · rw [abs_of_nonneg h, min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos h, min_eq_right (by linarith)]
      ring
  · simp [← hq]
  · rw [ite_eq_right (mul_pos_of_neg_of_neg hp hq).le.not_gt, abs_of_neg hp, abs_of_neg hq,
      abs_of_neg (add_neg hp hq)]
    ring

def tv (p q : ℝ) := (|p| + |q|) / 2

theorem balance (a b c d : ℝ) :
    tv (a+b) (c+d) + (opp a b + opp c d) =
    tv (a+c) (b+d) + (opp a c + opp b d) := by
  unfold tv
  linarith only [decompose a b, decompose c d, decompose a c, decompose b d]

theorem marginal (p q e f : ℝ) :
    tv (p+e) (q+f) ≤ tv p q + tv e f := by
  unfold tv
  linarith only [abs_add_le p e, abs_add_le q f]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem refine_label (u v : κ → ℝ) :
    tv (∑ r, u r) (∑ r, v r) ≤ ∑ r, tv (u r) (v r) := by
  unfold tv
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith only [Finset.abs_sum_le_sum_abs u Finset.univ,
    Finset.abs_sum_le_sum_abs v Finset.univ]

theorem local_step {a b c d e f h k : ℝ} (u v : κ → ℝ)
    (left : ∑ r, u r = a + c + h) (right : ∑ r, v r = b + d + k) :
    tv (a+b+e) (c+d+f) + (opp a b + opp c d) ≤
      (∑ r, tv (u r) (v r)) + (opp a c + opp b d) + tv e f + tv h k := by
  have hr := refine_label u v
  rw [left, right] at hr
  have ht := marginal (a+c+h) (b+d+k) (-h) (-k)
  rw [add_neg_cancel_right, add_neg_cancel_right] at ht
  have hn : tv (-h) (-k) = tv h k := by simp [tv]
  rw [hn] at ht
  linarith only [hr, ht, balance a b c d, marginal (a+b) (c+d) e f]

theorem transfer (a b c d e f h k : ι → ℝ) (u v : ι → κ → ℝ)
    (left : ∀ i, ∑ r, u i r = a i + c i + h i)
    (right : ∀ i, ∑ r, v i r = b i + d i + k i) :
    (∑ i, tv (a i + b i + e i) (c i + d i + f i)) +
        (∑ i, (opp (a i) (b i) + opp (c i) (d i))) ≤
      (∑ i, ∑ r, tv (u i r) (v i r)) +
      (∑ i, (opp (a i) (c i) + opp (b i) (d i))) +
      (∑ i, tv (e i) (f i)) + (∑ i, tv (h i) (k i)) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ local_step (a := a i) (b := b i) (c := c i) (d := d i)
       (e := e i) (f := f i) (u i) (v i) (left i) (right i))
  simp only [Finset.sum_add_distrib] at hs ⊢
  exact hs

theorem deficit {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tv (p-q) (r-s) ≤ (p+r + (q+s)) / 2 := by
  have h1 := abs_sub p q
  have h2 := abs_sub r s
  rw [abs_of_nonneg hp, abs_of_nonneg hq] at h1
  rw [abs_of_nonneg hr, abs_of_nonneg hs] at h2
  unfold tv
  linarith only [h1,h2]

end

end BeeKEM.ReceiptTransfer
