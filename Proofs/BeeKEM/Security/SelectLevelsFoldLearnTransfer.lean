module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLearnPick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

theorem accurate {r : Nat} (pos : 0 < n) (le : r ≤ n) (low : 16*d*r ≤ n) :
    n^d * 15 ≤ 16*(n-r)^d := by
  have bound := Portions.Training.union_count le d
  have h := Nat.mul_le_mul_right (n^d) low
  rw [mul_assoc 16 d,mul_assoc 16] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_left_comm n 16]
  omega

theorem transfer {m : Nat} (h : n^16 < 16*m^16) : 3*n < 4*m := by
  by_contra! le
  have upper := Nat.pow_le_pow_left le 16
  rw [mul_pow,mul_pow] at upper
  omega

theorem combine [Fintype X] (pos : 0 < Fintype.card X) (large : 0 < n)
    (cost : X → Nat) (small : 4*A.card ≤ Fintype.card X)
    (high : ∀ x ∉ A, 3*n < 4*cost x) :
    Fintype.card X * n < 2 * ∑ x, cost x := by
  classical
  have good : 3*Fintype.card X ≤ 4*(Aᶜ).card := by
    rw [card_compl]
    omega
  have lower : ∑ _x ∈ Aᶜ, 3*n ≤ ∑ x, 4*cost x := by
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _))
    exact fun x m ↦ (high x (mem_compl.mp m)).le
  rw [sum_const,smul_eq_mul,← mul_sum] at lower
  have h := Nat.mul_le_mul_right n good
  have positive := Nat.mul_pos pos large
  rw [mul_assoc,mul_assoc] at h
  rw [mul_left_comm _ 3] at lower
  omega

variable {J : Type}  {M : V → Finset J}

def blocks (M : V → Finset J) (d : Nat) (v : V) : Finset (Fin d → J) :=
  Fintype.piFinset fun _ ↦ M v

theorem block_mem {t : Fin d → J} : t ∈ blocks M d v ↔ ∀ i, t i ∈ M v :=
  Fintype.mem_piFinset

theorem block_card (M : V → Finset J) (d : Nat) (v : V) :
    (blocks M d v).card = (M v).card^d := by
  simp [blocks,Fintype.card_piFinset]

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
