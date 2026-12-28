module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignedWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

theorem step (zero : ∑ i, g i = 0) (v : ℤ) :
    ∑ i, (g i + v)^2 = (∑ i, g i ^ 2) + Fintype.card I*v^2 := by
  simp only [add_sq,sum_add_distrib,← sum_mul,← mul_sum,zero,mul_zero,zero_mul,add_zero,
    sum_const,card_univ,nsmul_eq_mul]

theorem moment (zero : ∑ i, g i = 0)
    (low : ∑ i, g i ^ 2 ≤ (Fintype.card I : ℤ)^3) (n : Nat) :
    ∑ x : Fin n → I, (∑ j, g (x j))^2 ≤
      (Fintype.card I : ℤ)^n*n*(Fintype.card I : ℤ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : (∑ x : Fin (n+1) → I, (∑ j, g (x j))^2) =
        ∑ x : Fin n → I, ∑ i, (g i + ∑ j, g (x j))^2 := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ I)).sum_comp,Fintype.sum_prod_type,sum_comm]
      simp only [Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [eq]
    simp only [step zero,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left low (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    ring

def center (g : I → ℤ) (i : I) := (Fintype.card I : ℤ)*g i - ∑ j, g j

theorem centered (g : I → ℤ) : ∑ i, center g i = 0 := by
  simp only [center,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,sub_self]

theorem square (g : I → ℤ) :
    ∑ i, (center g i)^2 =
      (Fintype.card I : ℤ)^2 * ∑ i, (g i)^2 - (Fintype.card I : ℤ)*(∑ i, g i)^2 := by
  simp only [center,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,mul_pow,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

theorem variance (small : ∀ i, (g i)^2 ≤ 1) :
    ∑ i, (center g i)^2 ≤ (Fintype.card I : ℤ)^3 := by
  rw [square]
  have le : (∑ i, g i ^ 2) ≤ (Fintype.card I : ℤ) := by
    simpa using sum_le_card_nsmul univ (fun i ↦ g i ^ 2) 1 (fun i _ ↦ small i)
  exact (sub_le_self _ (by positivity)).trans
    ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (pow_succ _ 2).symm)

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
