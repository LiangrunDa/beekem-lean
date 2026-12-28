import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.MultiView
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (r : X → ℕ) (k u : ℕ) : ℝ :=
  𝔼 x, if r x / 2^k = u then (1:ℝ) else 0

def tail (r : X → ℕ) (k t : ℕ) : ℝ :=
  𝔼 x, if t < r x / 2^k then (1:ℝ) else 0

def level (r : X → ℕ) (s : Y → ℕ) (b k : ℕ) : ℝ :=
  ∑ u ∈ range (2^(b-k)), (mass r k u - mass s k u)^2

def energy (r : X → ℕ) (s : Y → ℕ) (b : ℕ) : ℝ :=
  ∑ k ∈ range b, level r s b k

theorem level_nonneg (r : X → ℕ) (s : Y → ℕ) (b k : ℕ) :
    0 ≤ level r s b k := sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype X] in
theorem prefix_lt {r : X → ℕ} {b k : ℕ} (hr : ∀ x, r x < 2^b)
    (hk : k ≤ b) (x : X) : r x / 2^k < 2^(b-k) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
  exact hr x

private theorem mass_outside {r : X → ℕ} {b k u : ℕ} (hr : ∀ x, r x < 2^b)
    (hk : k ≤ b) (hu : 2^(b-k) ≤ u) : mass r k u = 0 := by
  have h (x : X) := (lt_of_lt_of_le (prefix_lt hr hk x) hu).ne
  simp [mass, h]

theorem mass_bound {r : X → ℕ} {s : Y → ℕ} {b k : ℕ}
    (hr : ∀ x, r x < 2^b) (hs : ∀ y, s y < 2^b) (hk : k ≤ b) (u : ℕ) :
    |mass r k u - mass s k u| ≤ Real.sqrt (level r s b k) := by
  by_cases hu : u < 2^(b-k)
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun v ↦ (mass r k v - mass s k v)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_range.mpr hu))
  · rw [mass_outside hr hk (le_of_not_gt hu), mass_outside hs hk (le_of_not_gt hu),
      sub_zero, abs_zero]
    exact Real.sqrt_nonneg _

private theorem binary_step (t x : ℕ) :
    (if t < x then (1:ℝ) else 0) =
      (if t / 2 < x / 2 then 1 else 0) +
      (if t % 2 = 0 then if x = t+1 then 1 else 0 else 0) := by
  split_ifs <;> first | norm_num1; done | omega

theorem tail_step (r : X → ℕ) (k t : ℕ) :
    tail r k t = tail r (k+1) (t/2) + (if t % 2 = 0 then mass r k (t+1) else 0) := by
  by_cases h : t % 2 = 0
  · rw [ite_eq_left h, tail, tail, mass, ← expect_add_distrib]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (binary_step t (r x / 2^k)).trans (by rw [ite_eq_left h])
  · rw [ite_eq_right h, add_zero, tail, tail]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (binary_step t (r x / 2^k)).trans (by rw [ite_eq_right h, add_zero])

private theorem tail_end {r : X → ℕ} {b : ℕ} (hr : ∀ x, r x < 2^b) (t : ℕ) :
    tail r b t = 0 := by
  have h (x : X) : r x / 2^b = 0 := Nat.div_eq_of_lt (hr x)
  simp [tail, h]

theorem tail_bound {r : X → ℕ} {s : Y → ℕ} {b : ℕ}
    (hr : ∀ x, r x < 2^b) (hs : ∀ y, s y < 2^b) (t : ℕ) :
    |tail r 0 t - tail s 0 t| ≤ ∑ k ∈ range b, Real.sqrt (level r s b k) := by
  let d := fun k ↦ tail r k (t / 2^k) - tail s k (t / 2^k)
  have hsum : |∑ k ∈ range b, (d (k+1) - d k)| = |tail r 0 t - tail s 0 t| := by
    rw [sum_range_sub]
    simp [d, tail_end hr, tail_end hs]
    exact abs_sub_comm _ _
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
  rw [abs_sub_comm]
  dsimp [d]
  rw [tail_step r k, tail_step s k, pow_succ, ← Nat.div_div_eq_div_mul,
    add_sub_add_comm, add_sub_cancel_left]
  split
  · exact mass_bound hr hs (mem_range.mp hk).le _
  · rw [sub_zero, abs_zero]
    exact Real.sqrt_nonneg _

theorem sum_square {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ)) f

theorem width_square (r : X → ℕ) (s : Y → ℕ) (b : ℕ) :
    (∑ k ∈ range b, Real.sqrt (level r s b k))^2 ≤ (b:ℝ) * energy r s b := by
  simpa only [energy, card_range, Real.sq_sqrt (level_nonneg _ _ _ _)] using
    sum_square (range b) (fun k ↦ Real.sqrt (level r s b k))

end Proofs.BeeKEM.Security.MultiView
