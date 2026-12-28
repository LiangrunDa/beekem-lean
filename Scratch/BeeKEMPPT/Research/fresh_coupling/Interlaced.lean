import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.Interlaced

noncomputable section

theorem cancel (main uniform oldAlt newAlt both : ℝ) :
    (main - uniform) - (main - oldAlt - (newAlt - both)) =
      (oldAlt - uniform) + (newAlt - both) := by
  ring

theorem fields (am at' tm tt : ℝ) :
    am - (am - at' - tm + tt) = at' + (tm - tt) := by
  ring

theorem ten (main x y xy r atM atR tmM tmR ttM ttR : ℝ) :
    (main - x - y + xy) -
      ((main - r) - (atM - atR) - (tmM - tmR) + (ttM - ttR)) =
    -x - y + xy + r + atM - atR + tmM - tmR - ttM + ttR := by
  ring

theorem six_errors (a b c d e f g h j : ℝ) :
    ((a - b + (c - d)) - (h - j)) ^ 2 ≤
      6 * ((a - b) ^ 2 + (c - e) ^ 2 + (d - f) ^ 2 +
        (f - g) ^ 2 + (e - h) ^ 2 + (g - j) ^ 2) := by
  have pair (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    linarith [sq_nonneg (x - y)]
  have triple (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  linarith [triple ((a - b) + (c - e)) ((f - d) + (g - f)) ((e - h) + (j - g)),
    pair (a - b) (c - e), pair (f - d) (g - f), pair (e - h) (j - g)]

variable {I J : Type} [Fintype I] [Fintype J]

def read (W : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) :=
  ∑ i, a i * ∑ j, W i j * b j

def gram (W : I → J → ℝ) (j k : J) := ∑ i, W i j * W i k

def cycle (W : I → J → ℝ) := ∑ j, ∑ k, gram W j k ^ 2

def mask {K : Type} (u v w r : K → K → ℝ) (a f m q : K) :=
  u a m * v a q * w f m * r f q

theorem mask_right (u v w r : I → I → ℝ) (a f : I) (W : I → I → ℝ) :
    (∑ m, ∑ q, mask u v w r a f m q * W m q) =
      read W (fun m ↦ u a m * w f m) (fun q ↦ v a q * r f q) := by
  simp only [read, mask, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ ↦ Finset.sum_congr rfl (fun q _ ↦ by ring))

theorem mask_left (u v w r : I → I → ℝ) (m q : I) (W : I → I → ℝ) :
    (∑ a, ∑ f, mask u v w r a f m q * W a f) =
      read W (fun a ↦ u a m * v a q) (fun f ↦ w f m * r f q) := by
  simp only [read, mask, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun f _ ↦ by ring))

theorem cycle_eq (W : I → J → ℝ) :
    cycle W = ∑ j, ∑ k, ∑ i, ∑ l, W i j * W i k * (W l j * W l k) := by
  simp only [cycle, gram, sq, Fintype.sum_mul_sum]

private theorem norm_eq (W : I → J → ℝ) (b : J → ℝ) :
    (∑ i, (∑ j, W i j * b j) ^ 2) =
      ∑ p : J × J, b p.1 * b p.2 * gram W p.1 p.2 := by
  simp only [sq, Fintype.sum_mul_sum]
  simp only [Fintype.sum_prod_type, gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl (fun i _ ↦ by ring)

theorem read_fourth (W : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) :
    read W a b ^ 4 ≤
      (∑ i, a i ^ 2) ^ 2 * (∑ j, b j ^ 2) ^ 2 * cycle W := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ ∑ j, W i j * b j)
  have h' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : J × J ↦ b p.1 * b p.2) (fun p ↦ gram W p.1 p.2)
  have hbb : (∑ p : J × J, (b p.1 * b p.2) ^ 2) = (∑ j, b j ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq (∑ j, b j ^ 2), Fintype.sum_mul_sum]
    simp only [mul_pow]
  have hcc : (∑ p : J × J, gram W p.1 p.2 ^ 2) = cycle W :=
    Fintype.sum_prod_type _
  rw [hbb, hcc, ← norm_eq] at h'
  unfold read
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) h 2) ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

end

end BeeKEMResearch.Interlaced

#print axioms BeeKEMResearch.Interlaced.six_errors
#print axioms BeeKEMResearch.Interlaced.ten
#print axioms BeeKEMResearch.Interlaced.mask_right
#print axioms BeeKEMResearch.Interlaced.mask_left
#print axioms BeeKEMResearch.Interlaced.cycle_eq
#print axioms BeeKEMResearch.Interlaced.read_fourth
