module

public import Scratch.BeeKEMPPT.Research.fresh_machine.CountSigns

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

theorem locate {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (k : ℕ) (hk : x ≤ r^k) :
    ∃ i ≤ k, r^i ≤ x ∧ x ≤ r*r^i := by
  induction k with
  | zero =>
    rw [pow_zero] at hk
    exact ⟨0, le_rfl, by simpa using hx, by simpa using hk.trans hr⟩
  | succ k ih =>
    rcases le_total x (r^k) with l|l
    · obtain ⟨i,hi,e⟩ := ih l
      exact ⟨i,by omega,e⟩
    · exact ⟨k,by omega,l,by simpa only [pow_succ'] using hk⟩

def factor (q : ℕ) := (1:ℝ) + 1 / (q:ℝ)

theorem factor_one (q : ℕ) : 1 ≤ factor q := le_add_of_nonneg_right (by positivity)

theorem factor_log (q : ℕ) : log (factor q) ≤ 1 / (q:ℝ) := by
  have h := log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (factor_one q))
  unfold factor at *
  linarith

theorem factor_pow {q : ℕ} (hq : 0 < q) (b : ℕ) : (2:ℝ)^b ≤ factor q ^ (q*b) := by
  have k := one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1/(q:ℝ) by positivity] :
    (-2:ℝ) ≤ 1/(q:ℝ)) q
  rw [mul_one_div_cancel (by positivity : (q:ℝ) ≠ 0),one_add_one_eq_two] at k
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) k _

abbrev Bucket (b q : ℕ) := Fin (q*b+2)

def numeral {b q : ℕ} (k : Bucket b q) :=
  if k.val = 0 then 0 else (factor q)^(k.val - 1)

theorem numeral_nn {b q : ℕ} (k : Bucket b q) : 0 ≤ numeral k := by
  have := factor_one q
  unfold numeral
  split
  · exact le_rfl
  · exact pow_nonneg (by linarith) _

theorem bucket_exists {b q : ℕ} (hq : 0 < q) {x : ℝ} (hx : x = 0 ∨ 1 ≤ x)
    (h : x ≤ (2:ℝ)^b) : ∃ k : Bucket b q, numeral k ≤ x ∧ x ≤ factor q * numeral k := by
  rcases hx with h0|h1
  · exact ⟨⟨0,by omega⟩,by simp [numeral,h0]⟩
  obtain ⟨i,hi,l,u⟩ := locate (factor_one q) h1 (q*b) (h.trans (factor_pow hq b))
  exact ⟨⟨i+1,by omega⟩, by simpa [numeral] using And.intro l u⟩

variable {S K : Type} [Fintype S] [Fintype K] [DecidableEq K]

def pushed (index : S → K) (f : S → ℝ) (k : K) :=
  ∑ s, if index s = k then f s else 0

theorem pushed_sum (index : S → K) (f : S → ℝ) : ∑ k, pushed index f k = ∑ s, f s := by
  unfold pushed
  rw [sum_comm]
  simp

theorem pushed_price (index : S → K) (f : S → ℝ) (g : K → ℝ) :
    ∑ k, pushed index f k * g k = ∑ s, f s * g (index s) := by
  unfold pushed
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype K] in
theorem pushed_nn (index : S → K) (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) (k : K) :
    0 ≤ pushed index f k :=
  sum_nonneg fun s _ ↦ by split <;> simp [hf]

omit [Fintype K] in
theorem pushed_zero (index : S → K) (f : S → ℝ) (k : K)
    (h : ∀ s, index s = k → f s = 0) : pushed index f k = 0 := by
  exact sum_eq_zero fun s _ ↦ by split <;> simp_all

end
end BeeKEM.GateFlow
