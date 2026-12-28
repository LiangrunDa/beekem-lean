module

public import Proofs.BeeKEM.PPT.Frontier.CensusSum

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Finset

variable {α : Type} (f : Nat → Nat → α → ℝ)

def box (i j : Nat) (x : α) :=
  (f i (j+1) x - f i j x) - (f (i+1) (j+1) x - f (i+1) j x)

def weight (i j : Nat) (x : α) :=
  f i (j+1) x + f i j x + f (i+1) (j+1) x + f (i+1) j x

theorem telescoping (n : Nat) (x : α) :
    ∑ i ∈ range n, ∑ j ∈ range n, box f i j x =
      (f 0 n x - f 0 0 x) - (f n n x - f n 0 x) := by
  refine Eq.trans ?_ (sum_range_sub' (fun i ↦ f i n x - f i 0 x) n)
  refine sum_congr rfl fun i _ ↦ ?_
  unfold box
  rw [sum_sub_distrib,sum_range_sub (fun j ↦ f i j x),sum_range_sub (fun j ↦ f (i+1) j x)]

theorem grid_bound (n : Nat) (L : Finset α) (ε : ℝ) (pos : 0 ≤ ε)
    (le : ∀ i j, ∑ x ∈ L, f i j x ≤ 1)
    (ok : ∀ i < n, ∀ j < n, ∀ x ∈ L, |box f i j x| ≤ ε * weight f i j x) :
    |∑ x ∈ L, ((f 0 n x - f 0 0 x) - (f n n x - f n 0 x))| ≤ (n : ℝ)^2 * (4 * ε) := by
  have swap : (∑ x ∈ L, ((f 0 n x - f 0 0 x) - (f n n x - f n 0 x))) =
      ∑ i ∈ range n, ∑ j ∈ range n, ∑ x ∈ L, box f i j x := by
    simp_rw [← telescoping f n]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [swap]
  calc
    _ ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, 4 * ε := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      exact relative L (f i (j+1)) (f i j) (f (i+1) (j+1)) (f (i+1) j) ε pos
        (le _ _) (le _ _) (le _ _) (le _ _) (ok i (mem_range.mp hi) j (mem_range.mp hj))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,pow_two,mul_assoc]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
