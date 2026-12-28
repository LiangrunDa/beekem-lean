module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def xlog (x : ℝ) := x * log x

def cost (x y : ℝ) := xlog (x+y) - xlog x - xlog y

@[simp] theorem xlog_zero : xlog 0 = 0 := by simp [xlog]

@[simp] theorem cost_left (x : ℝ) : cost 0 x = 0 := by simp [cost]

@[simp] theorem cost_right (x : ℝ) : cost x 0 = 0 := by simp [cost]

theorem cost_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cost x y := by
  rcases hx.eq_or_lt with a|a
  · simp [← a]
  rcases hy.eq_or_lt with b|b
  · simp [← b]
  unfold cost xlog
  linarith [mul_le_mul_of_nonneg_left (log_le_log a (le_add_of_nonneg_right hy)) hx,
    mul_le_mul_of_nonneg_left (log_le_log b (le_add_of_nonneg_left hx)) hy]

theorem xlog_mul (x y : ℝ) : xlog (x*y) = x*xlog y + y*xlog x := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  rw [xlog,xlog,xlog,log_mul a b]
  ring

theorem cost_scale (x y c : ℝ) : cost (x*c) (y*c) = cost x y * c := by
  simp only [cost,← add_mul,xlog_mul]
  ring

theorem gibbs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x * log y - xlog x ≤ y-x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,hy.le]
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [log_div hy.ne' h.ne', mul_sub x (y/x),mul_div_cancel₀ _ h.ne'] at e
  unfold xlog
  linarith

theorem major {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (hq : 0 < q)
    (s : p+q = 1) : cost x y ≤ -(x*log p + y*log q) := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have a : x = 0 := by linarith
    have b : y = 0 := by linarith
    simp [a,b]
  have a := gibbs hx (mul_pos hp h)
  have b := gibbs hy (mul_pos hq h)
  rw [log_mul hp.ne' h.ne'] at a
  rw [log_mul hq.ne' h.ne'] at b
  have r := congrArg (fun t : ℝ ↦ t * (x+y)) s
  change (p+q)*(x+y) = 1*(x+y) at r
  unfold cost xlog at *
  linarith

theorem attained {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cost x y = -(x*log (x/(x+y)) + y*log (y/(x+y))) := by
  have h := add_pos hx hy
  rw [log_div hx.ne' h.ne',log_div hy.ne' h.ne']
  unfold cost xlog
  ring

theorem superadd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cost a b + cost c d ≤ cost (a+c) (b+d) := by
  rcases (add_nonneg ha hc).eq_or_lt with h|h
  · have u : a = 0 := by linarith
    have v : c = 0 := by linarith
    simp [u,v]
  rcases (add_nonneg hb hd).eq_or_lt with k|k
  · have u : b = 0 := by linarith
    have v : d = 0 := by linarith
    simp [u,v]
  rw [attained h k]
  have ht := add_pos h k
  have eq : (a+c)/(a+c+(b+d)) + (b+d)/(a+c+(b+d)) = 1 := by
    rw [← add_div,div_self ht.ne']
  have cap := fun {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) ↦
    major hv hw (div_pos h ht) (div_pos k ht) eq
  linarith [cap ha hb,cap hc hd]

theorem ceiling {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cost a b ≤ (a+b) * log 2 := by
  have t := major ha hb (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [one_div,log_inv] at t
  linarith

theorem joint_cost (a b c d : ℝ) :
    cost (a+b) (c+d) + (cost a b + cost c d) =
      cost (a+c) (b+d) + (cost a c + cost b d) := by
  simp only [cost,show a+b+(c+d)=a+c+(b+d) by ring]
  ring

end
end BeeKEM.GateFlow
