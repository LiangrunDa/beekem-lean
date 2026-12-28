import Scratch.BeeKEMPPT.Research.matrix.PrefixMass

noncomputable section
namespace Proofs.BeeKEM.Security.MultiView
open Finset
open scoped BigOperators

def variation (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (2^b-1), |f (t+1) - f t|

theorem variation_nonneg (b : ℕ) (f : ℕ → ℝ) : 0 ≤ variation b f :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem monotone_variation (b : ℕ) {f : ℕ → ℝ} (mono : Monotone f) :
    variation b f = f (2^b-1) - f 0 := by
  have h (t : ℕ) : |f (t+1) - f t| = f (t+1) - f t :=
    abs_of_nonneg (sub_nonneg.mpr (mono (Nat.le_succ _)))
  simp only [variation, h, sum_range_sub]

def clipped (L : ℝ) (decode : ℕ → ℝ) (u : ℕ) := min 1 (max (-1) (L + decode u))

theorem clipped_variation (b : ℕ) (L : ℝ) {decode : ℕ → ℝ} (mono : Monotone decode) :
    variation b (clipped L decode) ≤ 2 := by
  have hm : Monotone (clipped L decode) := fun _ _ h ↦
    min_le_min le_rfl (max_le_max le_rfl (add_le_add le_rfl (mono h)))
  rw [monotone_variation b hm]
  have h₁ : clipped L decode (2^b - 1) ≤ 1 := min_le_left _ _
  have h₂ : -1 ≤ clipped L decode 0 := le_min (by norm_num) (le_max_left _ _)
  exact (sub_le_sub h₁ h₂).trans (by norm_num)

theorem expand {x b : ℕ} (hx : x < 2^b) (f : ℕ → ℝ) :
    f x = f 0 + ∑ t ∈ range (2^b-1), (f (t+1) - f t) * (if t < x then 1 else 0) := by
  have equality : (range (2^b-1)).filter (fun t ↦ t < x) = range x := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, equality, sum_range_sub, add_sub_cancel]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def gap (r : X → ℕ) (s : Y → ℕ) (f : ℕ → ℝ) :=
  (𝔼 x, f (r x)) - 𝔼 y, f (s y)

theorem parts {r : X → ℕ} {b : ℕ} (hr : ∀ x, r x < 2^b) (f : ℕ → ℝ) :
    (𝔼 x, f (r x)) =
      f 0 + ∑ t ∈ range (2^b-1), (f (t+1) - f t) * tail r 0 t := by
  simp only [tail, pow_zero, Nat.div_one, mul_expect, ← expect_sum_comm]
  rw [← Fintype.expect_const (ι := X) (f 0), ← expect_add_distrib]
  exact expect_congr rfl fun x _ ↦ expand (hr x) f

theorem gap_bound {r : X → ℕ} {s : Y → ℕ} {b : ℕ} (hr : ∀ x, r x < 2^b)
    (hs : ∀ y, s y < 2^b) (f : ℕ → ℝ) :
    |gap r s f| ≤ variation b f * ∑ k ∈ range b, Real.sqrt (level r s b k) := by
  rw [gap, parts hr, parts hs, add_sub_add_left_eq_sub, ← sum_sub_distrib, variation, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (tail_bound hr hs t) (abs_nonneg _)

theorem gap_square {r : X → ℕ} {s : Y → ℕ} {b : ℕ} {V : ℝ}
    (hr : ∀ x, r x < 2^b) (hs : ∀ y, s y < 2^b) {f : ℕ → ℝ} (hf : variation b f ≤ V) :
    (gap r s f)^2 ≤ (V^2 * (b:ℝ)) * energy r s b := by
  have h := (gap_bound hr hs f).trans
    (mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
  have bound := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at bound
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (width_square r s b) (sq_nonneg _))

end Proofs.BeeKEM.Security.MultiView
