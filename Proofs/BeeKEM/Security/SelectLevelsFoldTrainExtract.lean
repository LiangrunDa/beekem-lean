module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

variable {d : Nat}

theorem half {r : Nat} (le : r ≤ n) (yes : n^d < 2*(n-r)^d) :
    d*r ≤ 2*n := by
  have pos : 0 < (n-r)^d := by omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (d+1)*r*(n-r)^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ ≤ n^(d+1) := one_hit _ _ _ le
    _ = n^d*n := pow_succ ..
    _ ≤ 2*(n-r)^d*n := Nat.mul_le_mul_right _ yes.le
    _ = _ := by ac_rfl

variable [Fintype J]

theorem Majority.witness (yes : Majority π A c l d) :
    ∃ t : Fin l → J, d*(reject π A c t).card ≤ 2*Fintype.card J := by
  by_contra! no
  apply yes.not_ge
  rw [success,mul_sum]
  have never (t : Fin l → J) :
      2*(passes π A c t d).card ≤ Fintype.card J^d := by
    rw [passes_card]
    exact le_of_not_gt fun lt ↦ (no t).not_ge (half (card_le_univ _) lt)
  have h := sum_le_card_nsmul univ _ _ (fun t _ ↦ never t)
  rwa [card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul] at h

theorem Majority.extract (yes : Majority π A c l d) (h : Good ok A c)
    (w : Load π A m) (enough : 2*n*m ≤ d) :
    ∃ D : Finset V, D.card ≤ l*m ∧ n*(missed ok A D).card ≤ Fintype.card J := by
  obtain ⟨t,small⟩ := yes.witness
  refine ⟨_,w.size c t,?_⟩
  have le := (card_le_card (missed_sub h π t)).trans (w.unseen_le c t)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ le).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ enough).trans small

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
