module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMaxColorWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

namespace Rotation

variable {r t : Nat}

abbrev Row (I : Type) (n : Nat) := (Fin n → I) × (Fin n → I)

theorem tail {factor : Nat} (pos : 0 < Fintype.card I) (small : ∀ i, (g i)^2 ≤ 1)
    (hn : 0 < n) (large : factor*a^2 ≤ n) :
    factor*(far g a n).card ≤ Fintype.card (Fin n → I) := by
  have h := (charge g a n).trans (mul_le_mul_of_nonneg_left
    (moment (centered g) (variance small) n) (by positivity))
  let N : ℤ := Fintype.card I
  have hN : 0 < N := by dsimp [N]; exact_mod_cast pos
  have ha : (factor : ℤ)*(a : ℤ)^2 ≤ n := by exact_mod_cast large
  rw [Fintype.card_fun,Fintype.card_fin]
  suffices (factor : ℤ)*((far g a n).card : ℤ) ≤ N^n by
    dsimp [N] at this
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N*(n : ℤ))^2)
  calc
    _ = factor*(((far g a n).card : ℤ) * (N*n)^2) := mul_assoc ..
    _ ≤ factor*((a : ℤ)^2 * (N^n*n*N^2)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = factor*(a : ℤ)^2 * (N^n*n*N^2) := (mul_assoc ..).symm
    _ ≤ n * (N^n*n*N^2) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

noncomputable def bad (p : Bool → I → Bool) (a n : Nat) : Finset (Row I n) := by
  classical
  let F := far (sign p) a n
  exact (F ×ˢ univ) ∪ (univ ×ˢ F)

theorem good {y : Row I n} :
    y ∉ bad p a n ↔ Near (sign p) a y.1 ∧ Near (sign p) a y.2 := by
  classical
  simp only [bad,mem_union,mem_product,mem_univ,true_and,and_true,mem_far,not_or,not_not]

theorem rare_bad (pos : 0 < Fintype.card I) (hn : 0 < n) (large : 32*a^2 ≤ n) :
    16*(bad p a n).card ≤ Fintype.card (Row I n) := by
  classical
  have low := tail pos (small p) hn large
  unfold bad Row
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  rw [card_product,card_product,card_univ,Fintype.card_prod,mul_comm (Fintype.card _)]
  have le := Nat.mul_le_mul_right (Fintype.card (Fin n → I)) low
  rw [mul_assoc] at le
  omega

theorem uniform [Fintype V] (P : V → Bool → I → Bool) (pos : 0 < Fintype.card I)
    (hn : 0 < n) (large : 32*a^2 ≤ n) (s : Nat) :
    ∃ B : Finset (Fin s → Row I n),
      2^s*B.card ≤ Fintype.card V * Fintype.card (Fin s → Row I n) ∧
      ∀ y ∉ B, ∀ v, 2*count (bad (P v) a n) y < s := by
  classical
  let E := fun v ↦ wins (bad (P v) a n) s
  have le (v) : 2^s*(E v).card ≤ Fintype.card (Row I n)^s :=
    rare (rare_bad pos hn large) s
  refine ⟨univ.biUnion E,?_,?_⟩
  · refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_card_nsmul _ _ _ (fun v _ ↦ le v)).trans_eq
      (by rw [card_univ,smul_eq_mul,Fintype.card_fun (α := Fin s),Fintype.card_fin])
  intro y out v
  exact lt_of_not_ge fun h ↦ out (mem_biUnion.mpr ⟨v,mem_univ _,mem_wins.mpr h⟩)

end Rotation

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
