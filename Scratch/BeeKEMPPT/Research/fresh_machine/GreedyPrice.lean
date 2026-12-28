module

public import Scratch.BeeKEMPPT.Research.fresh_machine.HarmonicMesh
public import Scratch.BeeKEMPPT.Research.fresh_machine.Greedy

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

def fee (N : ℕ) (x y : ℝ) :=
  (range (N+1)).inf' nonempty_range_add_one (fun j ↦ tangent N j x y)

theorem fee_lower (N : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cost x y ≤ fee N x y :=
  le_inf' _ _ fun _ hj ↦ tangent_lower (Nat.le_of_lt_succ (mem_range.mp hj)) hx hy

theorem fee_upper {N : ℕ} (hN : 0 < N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fee N x y ≤ cost x y + 4*(x+y)/N := by
  obtain ⟨j,hj,h⟩ := tangent_upper hN hx hy
  exact (inf'_le (fun j ↦ tangent N j x y) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans h

theorem fee_scale (N : ℕ) (x y c : ℝ) (hc : 0 ≤ c) : fee N (x*c) (y*c) = fee N x y * c := by
  unfold fee
  have eq (j : ℕ) : tangent N j (x*c) (y*c) = tangent N j x y * c := by
    unfold tangent
    ring
  apply le_antisymm
  · obtain ⟨j,hj,q⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := N))
      (fun j ↦ tangent N j x y)
    rw [q,← eq]
    exact inf'_le _ hj
  · refine le_inf' _ _ fun j hj ↦ ?_
    rw [eq]
    exact mul_le_mul_of_nonneg_right (inf'_le _ hj) hc

variable {n : ℕ}

def meter (N : ℕ) (L : PairLaw n) (p : Path) :=
  fee N (L.a.val p) (L.b.val p) + fee N (L.c.val p) (L.d.val p)

def tableMass (L : PairLaw n) (p : Path) :=
  (L.a.val p + L.b.val p) + (L.c.val p + L.d.val p)

theorem meter_lower (N : ℕ) (L : PairLaw n) (p : Path) :
    forward L p ≤ meter N L p :=
  add_le_add (fee_lower N (L.a.nn p) (L.b.nn p)) (fee_lower N (L.c.nn p) (L.d.nn p))

theorem meter_upper {N : ℕ} (hN : 0 < N) (L : PairLaw n) (p : Path) :
    meter N L p ≤ forward L p + 4*tableMass L p/N := by
  unfold meter forward entropy tableMass
  simp only
  have a := fee_upper hN (L.a.nn p) (L.b.nn p)
  have b := fee_upper hN (L.c.nn p) (L.d.nn p)
  simp only [div_eq_mul_inv] at a b ⊢
  linarith

theorem meter_both {N : ℕ} (hN : 0 < N) (L : PairLaw 1) (full : tableMass L [] = 1) :
    meter N L [false] + meter N L [true] ≤
      (forward L [false] + forward L [true]) + 4/N := by
  have eq : tableMass L [false] + tableMass L [true] = 1 := by
    rw [← full]
    unfold tableMass
    rw [L.a.split [] (by simp),L.b.split [] (by simp),
      L.c.split [] (by simp),L.d.split [] (by simp)]
    ring
  have h := add_le_add (meter_upper hN L [false]) (meter_upper hN L [true])
  refine h.trans_eq ?_
  rw [add_add_add_comm,← add_div,← mul_add,eq,mul_one]

variable {E : Type} (s : Finset E) (u : E → ℝ) (L : E → PairLaw 1)

def volumePrice (N : ℕ) (p : Path) : ℝ := ∑ e ∈ s, u e * meter N (L e) p

theorem round_step {N : ℕ} (hN : 0 < N) {d : ℝ}
    (nn : ∀ e ∈ s, 0 ≤ u e)
    (full : ∀ e ∈ s, tableMass (L e) [] = 1)
    (step : d + ∑ e ∈ s, u e * (forward (L e) [false] + forward (L e) [true]) ≤
      ∑ e ∈ s, u e * forward (L e) []) :
    (2 * volumePrice s u L N [false] + 2 * volumePrice s u L N [true])/2 + d ≤
      volumePrice s u L N [] + (∑ e ∈ s, u e) * (4/N) := by
  have l := sum_le_sum (s := s) fun e he ↦
    mul_le_mul_of_nonneg_left (meter_both hN (L e) (full e he)) (nn e he)
  have r := sum_le_sum (s := s) fun e he ↦
    mul_le_mul_of_nonneg_left (meter_lower N (L e) []) (nn e he)
  simp only [mul_add,sum_add_distrib] at l step
  rw [sum_mul]
  unfold volumePrice
  linarith

theorem grid_size {N : ℕ} (hN : 0 < N) {m ε : ℝ} (hm : 0 ≤ m)
    (budget : ∑ e ∈ s, u e ≤ m * s.card)
    (tight : 16*s.card ≤ N*ε^2) :
    (∑ e ∈ s, u e) * (4/N) ≤ m*ε^2/4 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  field_simp
  linarith [mul_le_mul_of_nonneg_left tight hm]

end
end BeeKEM.GateFlow
