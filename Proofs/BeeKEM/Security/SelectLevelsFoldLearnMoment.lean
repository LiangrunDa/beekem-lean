module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

noncomputable def count (A : Finset X) (t : Fin s → X) : Nat := by
  classical
  exact (univ.filter fun i ↦ t i ∈ A).card

variable [Fintype X]

noncomputable def wins (A : Finset X) (s : Nat) :=
  univ.filter fun t : Fin s → X ↦ s ≤ 2 * count A t

theorem mem_wins : t ∈ wins A s ↔ s ≤ 2 * count A t := by
  simp only [wins,mem_filter,mem_univ,true_and]

theorem either [DecidableEq X] (A : Finset X) (t : Fin s → X) :
    t ∈ wins A s ∨ t ∈ wins Aᶜ s := by
  have sum : count A t + count Aᶜ t = s := by
    unfold count
    have eq := card_filter_add_card_filter_not (s := univ) (fun i ↦ t i ∈ A)
    rw [card_univ,Fintype.card_fin] at eq
    refine Eq.trans ?_ eq
    congr 2 <;> ext i <;> simp
  simp only [mem_wins]
  omega

open scoped Classical in
theorem mass (A : Finset X) :
    (∑ x : X, if x ∈ A then 16 else 1 : Nat) = Fintype.card X + 15*A.card := by
  calc
    _ = ∑ x : X, (1 + 15*(if x ∈ A then 1 else 0)) := by
      apply sum_congr rfl
      intro x _
      split <;> decide
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_boole]
      simp

theorem moment (A : Finset X) (s : Nat) :
    (∑ t : Fin s → X, 16^(count A t)) = (Fintype.card X + 15*A.card)^s := by
  classical
  calc
    _ = ∑ t : Fin s → X, ∏ i : Fin s, if t i ∈ A then (16 : Nat) else 1 := by
      apply sum_congr rfl
      intro t _
      rw [← prod_filter (fun i ↦ t i ∈ A) (fun _ ↦ (16 : Nat)),prod_const]
      rfl
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin s) (x : X) ↦ if x ∈ A then (16 : Nat) else 1)]
      simp only [mass,prod_const,card_univ,Fintype.card_fin]

theorem rare (low : 16*A.card ≤ Fintype.card X) (s : Nat) :
    2^s * (wins A s).card ≤ Fintype.card X^s := by
  have lt : (wins A s).card * 4^s ≤ (Fintype.card X + 15*A.card)^s := by
    rw [← smul_eq_mul,← sum_const,← moment]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ ↦ Nat.zero_le _))
    intro t h
    have le := Nat.pow_le_pow_right (by decide : 0 < 4) (mem_wins.mp h)
    rw [pow_mul] at le
    exact le
  have le := lt.trans (Nat.pow_le_pow_left (show Fintype.card X + 15*A.card ≤
    2*Fintype.card X by omega) s)
  rw [mul_pow,show (4:Nat)^s = 2^s*2^s by rw [← mul_pow]; rfl] at le
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:Nat)^s)
  exact (show 2^s*(2^s*(wins A s).card) = (wins A s).card * (2^s*2^s) by ac_rfl).le.trans le

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
