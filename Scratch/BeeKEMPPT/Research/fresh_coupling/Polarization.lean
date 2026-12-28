import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace BeeKEMResearch.Polarization

noncomputable section

variable {I J : Type}

def rectangle (H : I → J → ℝ) (i k : I) (j l : J) :=
  H i j - H i l - (H k j - H k l)

def polar (H : Bool → Bool → Bool → Bool → ℝ) :=
  ∑ i, ∑ j, rectangle (H i j) i (!i) j (!j)

theorem sixteen (H : Bool → Bool → Bool → Bool → ℝ) :
    polar H = ∑ i, ∑ j, ∑ k, ∑ l, if (i == k) = (j == l) then H i j k l else -H i j k l := by
  simp [polar, rectangle]
  ring

variable [DecidableEq I] [DecidableEq J]

def profile (B C R : ℝ) (i : I) (j : J) (k : I) (l : J) :=
  if i = k then (if j = l then R else C) else B

theorem picked (B C R : ℝ) (i k : I) (j l : J) (hi : i ≠ k) (hj : j ≠ l) :
    rectangle (profile B C R i j) i k j l = R - C := by
  simp [rectangle, profile, hi, hj]

theorem isolated (B C R : ℝ) (i p k : I) (j q l : J) (hi : i ≠ p) (hj : j ≠ q) :
    rectangle (profile B C R i j) k p l q =
      if i = k ∧ j = l then R - C else 0 := by
  simp only [rectangle, profile, ite_eq_right hi, ite_eq_right hj]
  by_cases hk : i = k <;> by_cases hl : j = l <;> simp [hk, hl]

theorem isolate_error (H : I → J → ℝ) (B C R : ℝ) (i p k : I) (j q l : J)
    (hi : i ≠ p) (hj : j ≠ q) :
    let e := fun x y ↦ H x y - profile B C R i j x y
    (rectangle H k p l q - (if i = k ∧ j = l then R - C else 0)) ^ 2 ≤
      4 * (e k l ^ 2 + e k q ^ 2 + e p l ^ 2 + e p q ^ 2) := by
  let e := fun x y ↦ H x y - profile B C R i j x y
  have he : rectangle H k p l q - (if i = k ∧ j = l then R - C else 0) =
      e k l - e k q - (e p l - e p q) := by
    rw [← isolated B C R i p k j q l hi hj]
    unfold e rectangle
    ring
  rw [he]
  change (e k l - e k q - (e p l - e p q)) ^ 2 ≤
    4 * (e k l ^ 2 + e k q ^ 2 + e p l ^ 2 + e p q ^ 2)
  linarith [sq_nonneg (e k l + e k q), sq_nonneg (e p l + e p q),
    sq_nonneg ((e k l - e k q) + (e p l - e p q))]

theorem polar_profile (B C R : Bool → Bool → ℝ) :
    polar (fun i j ↦ profile (B i j) (C i j) (R i j) i j) =
      ∑ i, ∑ j, (R i j - C i j) := by
  simp [polar, rectangle, profile]

variable [Fintype I] [Fintype J]

abbrev Cell (I J : Type) := I × J × I × J

def diagonal (G : I → J → ℝ) (c : Cell I J) :=
  if c.1 = c.2.2.1 ∧ c.2.1 = c.2.2.2 then G c.1 c.2.1 else 0

theorem diagonal_sum (G : I → J → ℝ) (w : Cell I J → ℝ) :
    (∑ c, w c * diagonal G c) = ∑ i, ∑ j, w (i,j,i,j) * G i j := by
  simp [diagonal, Fintype.sum_prod_type, mul_ite, ite_and]

theorem weighted (G : I → J → ℝ) (w D : Cell I J → ℝ) :
    ((∑ c, w c * D c) - ∑ i, ∑ j, w (i,j,i,j) * G i j) ^ 2 ≤
      (∑ c, w c ^ 2) * ∑ c, (D c - diagonal G c) ^ 2 := by
  rw [← diagonal_sum G w, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun c ↦ D c - diagonal G c)

end

end BeeKEMResearch.Polarization

#print axioms BeeKEMResearch.Polarization.sixteen
#print axioms BeeKEMResearch.Polarization.isolate_error
#print axioms BeeKEMResearch.Polarization.weighted
