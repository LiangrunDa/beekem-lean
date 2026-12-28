module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedMoment

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

def Near (g : I → ℤ) (a : Nat) (x : Fin n → I) :=
  (a : ℤ) * |∑ j, center g (x j)| ≤ (Fintype.card I : ℤ)*n

noncomputable def far (g : I → ℤ) (a n : Nat) : Finset (Fin n → I) := by
  classical
  exact univ.filter fun x ↦ ¬Near g a x

theorem mem_far : x ∈ far g a n ↔ ¬Near g a x := by
  classical
  simp only [far,mem_filter,mem_univ,true_and]

theorem charge (g : I → ℤ) (a n : Nat) :
    ((far g a n).card : ℤ) * ((Fintype.card I : ℤ)*n)^2 ≤
      (a : ℤ)^2 * ∑ x : Fin n → I, (∑ j, center g (x j))^2 := by
  rw [← nsmul_eq_mul,← sum_const,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ ↦ by positivity))
  intro x hx
  have lt := lt_of_not_ge (mem_far.mp hx)
  rw [← mul_pow,sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℤ)*n),
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a : ℤ))]
  exact lt.le

theorem bound (pos : 0 < Fintype.card I) (small : ∀ i, (g i)^2 ≤ 1)
    (hn : 0 < n) (large : 16*a^2 ≤ n) :
    16*(far g a n).card ≤ Fintype.card (Fin n → I) := by
  have h := (charge g a n).trans (mul_le_mul_of_nonneg_left
    (moment (centered g) (variance small) n) (by positivity))
  let N : ℤ := Fintype.card I
  have hN : 0 < N := by dsimp [N]; exact_mod_cast pos
  have ha : 16*(a : ℤ)^2 ≤ n := by exact_mod_cast large
  rw [Fintype.card_fun,Fintype.card_fin]
  suffices 16*((far g a n).card : ℤ) ≤ N^n by
    dsimp [N] at this
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N*(n : ℤ))^2)
  calc
    _ = 16*(((far g a n).card : ℤ) * (N*n)^2) := mul_assoc ..
    _ ≤ 16*((a : ℤ)^2 * (N^n*n*N^2)) := mul_le_mul_of_nonneg_left h (by decide)
    _ = 16*(a : ℤ)^2 * (N^n*n*N^2) := (mul_assoc ..).symm
    _ ≤ n * (N^n*n*N^2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
