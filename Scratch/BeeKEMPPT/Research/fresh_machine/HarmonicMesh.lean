module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateMass
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def quoteQ (N j : ℕ) : ℚ := harmonic (N+1) - harmonic j

def priorQ (N j : ℕ) : ℝ := ((j:ℝ)+1)/(N+2)

theorem prior_pos (N j : ℕ) : 0 < priorQ N j := by
  unfold priorQ
  positivity

theorem quote_lower {N j : ℕ} (hj : j ≤ N) : -log (priorQ N j) ≤ quoteQ N j := by
  have l := strictMono_eulerMascheroniSeq (Nat.lt_succ_of_le hj)
  rw [eulerMascheroniSeq,eulerMascheroniSeq,Nat.cast_add_one] at l
  rw [priorQ,log_div (by positivity) (by positivity),quoteQ,Rat.cast_sub]
  rw [show (N:ℝ)+2 = N+1+1 by ring]
  linarith

theorem quote_upper (N j : ℕ) :
    (quoteQ N j:ℝ) ≤ -log (priorQ N j) + 1/(j+1) := by
  have l := eulerMascheroniSeq_lt_eulerMascheroniSeq' (N+1) (j+1)
  rw [eulerMascheroniSeq,eulerMascheroniSeq',ite_eq_right (Nat.succ_ne_zero _),
    harmonic_succ j,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_add_one,Nat.cast_add_one] at l
  rw [priorQ,log_div (by positivity) (by positivity),quoteQ,Rat.cast_sub,one_div]
  rw [show (N:ℝ)+2 = N+1+1 by ring]
  linarith

def tangent (N j : ℕ) (x y : ℝ) :=
  x * (quoteQ N j:ℝ) + y * (quoteQ N (N-j):ℝ)

theorem tangent_lower {N j : ℕ} (hj : j ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cost x y ≤ tangent N j x y := by
  have q : priorQ N j + priorQ N (N-j) = 1 := by
    rw [priorQ,priorQ,Nat.cast_sub hj,← add_div]
    exact (div_eq_iff (by positivity)).mpr (by ring)
  have a := major hx hy (prior_pos _ _) (prior_pos _ _) q
  unfold tangent
  linarith [mul_le_mul_of_nonneg_left (quote_lower hj) hx,
    mul_le_mul_of_nonneg_left (quote_lower (Nat.sub_le N j)) hy]

theorem choose_phase (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ j ≤ N, N*x ≤ ((j:ℝ)+1)*(x+y) ∧ N*y ≤ (((N-j:ℕ):ℝ)+1)*(x+y) := by
  rcases (add_nonneg hx hy).eq_or_lt with e|e
  · exact ⟨0,Nat.zero_le _,by rw [← e]; simp [show x=0 by linarith],
      by rw [← e]; simp [show y=0 by linarith]⟩
  let j := ⌊(N:ℝ)*x/(x+y)⌋₊
  have h : (j:ℝ) ≤ (N:ℝ)*x/(x+y) := Nat.floor_le (by positivity)
  have k : ((N:ℝ)*x/(x+y)) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have l : (j:ℝ) ≤ N := h.trans ((div_le_iff₀ e).mpr (by nlinarith))
  have d : j ≤ N := Nat.cast_le.mp l
  refine ⟨j,d,((div_lt_iff₀ e).mp k).le,?_⟩
  rw [Nat.cast_sub d]
  linarith [(le_div_iff₀ e).mp h]

theorem quote_cost {x w : ℝ} {N j : ℕ} (hw : 0 < w) (hx : 0 ≤ x) (hN : 0 < N)
    (hj : N*x ≤ ((j:ℝ)+1)*w) :
    x*(quoteQ N j:ℝ) ≤ x * log w - xlog x + x * (2/N) + w/N := by
  rcases hx.eq_or_lt with eq|ex
  · rw [← eq,xlog_zero]
    simp only [zero_mul,zero_sub]
    positivity
  have pn : (0:ℝ) < N := by exact_mod_cast hN
  have u : x ≤ (priorQ N j) * w * (((N:ℝ)+2)/N) := by
    rw [priorQ]
    field_simp
    linarith
  have le := log_le_log ex u
  rw [log_mul (mul_pos (prior_pos _ _) hw).ne' (by positivity),
    log_mul (prior_pos _ _).ne' hw.ne'] at le
  have extra : log (((N:ℝ)+2)/N) ≤ 2/N := by
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have c : x * (1/((j:ℝ)+1)) ≤ w/N := by
    field_simp
    linarith
  unfold xlog
  linarith [mul_le_mul_of_nonneg_left (quote_upper N j) hx,
    mul_le_mul_of_nonneg_left le hx,mul_le_mul_of_nonneg_left extra hx]

theorem tangent_upper {N : ℕ} (hN : 0 < N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ j ≤ N, tangent N j x y ≤ cost x y + 4*(x+y)/N := by
  rcases (add_nonneg hx hy).eq_or_lt with a|a
  · exact ⟨0,Nat.zero_le _,by simp [show x=0 by linarith,show y=0 by linarith,tangent]⟩
  obtain ⟨j,hj,l,r⟩ := choose_phase N hx hy
  refine ⟨j,hj,?_⟩
  have e := quote_cost a hx hN l
  have f := quote_cost a hy hN r
  rw [cost,tangent,xlog]
  simp only [div_eq_mul_inv] at e f ⊢
  linarith

end
end BeeKEM.GateFlow
