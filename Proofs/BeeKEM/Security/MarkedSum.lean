module

public import Proofs.BeeKEM.Security.Reduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Averaging

open Finset

theorem grid_div (i : Nat) {m j : Nat} (hj : j < m) : (i*m+j) / m = i := by
  rw [Nat.mul_comm i, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]

theorem grid_mod (i : Nat) {m j : Nat} (hj : j < m) : (i*m+j) % m = j :=
  Nat.mul_add_mod_of_lt hj

theorem grid_lt {i j c m : Nat} (hi : i < c) (hj : j < m) : i*m+j < c*m := by
  calc
    _ < i*m+m := Nat.add_lt_add_left hj _
    _ = (i+1)*m := (Nat.succ_mul i m).symm
    _ ≤ _ := Nat.mul_le_mul_right m hi

theorem grid_unpair (t m : Nat) : (t / m)*m + t % m = t := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem grid_coords {t c m : Nat} (ht : t < c*m) : t / m < c ∧ t % m < m := by
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro eq; simp [eq] at ht)
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr ht, Nat.mod_lt _ pos⟩

theorem sum_grid (c m : Nat) (f : Nat → ℝ) :
    (∑ i ∈ range c, ∑ j ∈ range m, f (i*m+j)) = ∑ t ∈ range (c*m), f t := by
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

variable {B C : Type*}

theorem signed_grid (p q : Nat → Nat → ℝ) (c m L : Nat) (h : Nat → Nat)
    (u : Plan B) (v : Plan C) {H : B → Bool → ℝ} {E : C → Bool → ℝ}
    (paths : ∀ i < c, ∀ j < m, let t := i*m+j
      h t ≤ L ∧ Path H E (u t) (v t) (h t) (p i j) (q i j)) :
    (∑ i ∈ range c, ∑ j ∈ range m, (p i j - q i j)) =
      2 * ((c*m : Nat) : ℝ) * L * ((uniform H (c*m) L h u true - uniform H (c*m) L h u false) +
        (uniform E (c*m) L h v true - uniform E (c*m) L h v false)) := by
  rw [mul_add, uniform_signed, uniform_signed, ← sum_add_distrib, ← sum_grid]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  obtain ⟨le, path⟩ := paths i (mem_range.mp hi) j (mem_range.mp hj)
  exact path.signed le

theorem bound_grid (p q : Nat → Nat → ℝ) (c m L : Nat) (h : Nat → Nat)
    (u : Plan B) (v : Plan C) {H : B → Bool → ℝ} {E : C → Bool → ℝ}
    (paths : ∀ i < c, ∀ j < m, let t := i*m+j
      h t ≤ L ∧ Path H E (u t) (v t) (h t) (p i j) (q i j)) :
    |∑ i ∈ range c, ∑ j ∈ range m, (p i j - q i j)| ≤
      2 * ((c*m : Nat) : ℝ) * L *
        (Hybrid.gap (uniform H (c*m) L h) u + Hybrid.gap (uniform E (c*m) L h) v) := by
  rw [signed_grid p q c m L h u v paths, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((c*m : Nat) : ℝ) * L)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Proofs.BeeKEM.Security.Averaging
