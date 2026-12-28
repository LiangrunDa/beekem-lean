module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

variable {d : Nat}

theorem union_count {r : Nat} (le : r ≤ n) (d : Nat) :
    n * n^d ≤ n*(n-r)^d + d*r*n^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.mul_le_mul_right (n*r) (Nat.pow_le_pow_left (Nat.sub_le n r) d)
    rw [pow_succ,pow_succ]
    refine (show n*(n^d*n) = n*n^d*n by ac_rfl).le.trans
      ((Nat.mul_le_mul_right _ ih).trans ?_)
    have rearrange : n*(n-r)^d*n = n*(n-r)^d*(n-r) + (n-r)^d*(n*r) := by
      rw [show (n-r)^d*(n*r) = n*(n-r)^d*r by ac_rfl,← mul_add,Nat.sub_add_cancel le]
    rw [add_mul,rearrange]
    nlinarith only [h]

variable [Fintype J]

theorem count_bound (π : X → J) (A : Finset X) (c : X → Option V) (l d : Nat) :
    Fintype.card J * (Fintype.card J^l * Fintype.card J^d) ≤
      Fintype.card J * success π A c l d + d * loss π A c l * Fintype.card J^d := by
  let N := Fintype.card J
  have step (t : Fin l → J) :
      N * N^d ≤ N*(passes π A c t d).card + d*(unseen π A c t).card*N^d := by
    rw [passes_card]
    exact (union_count (card_le_univ (reject π A c t)) d).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (reject_le π A c t))) _)
  have h := sum_le_sum (s := univ) fun t _ ↦ step t
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    ← mul_sum,← sum_mul,← mul_sum] at h
  simpa only [N,success,loss,mul_left_comm (Fintype.card J ^ l)] using h

theorem majority (pos : 0 < Fintype.card J)
    (low : 4*d*loss π A c l ≤ Fintype.card J * Fintype.card J^l) :
    Majority π A c l d := by
  have bound := count_bound π A c l d
  have le := Nat.mul_le_mul_right (Fintype.card J^d) low
  rw [mul_assoc 4 d, mul_assoc 4, mul_assoc (Fintype.card J)] at le
  have positive : 0 < Fintype.card J * (Fintype.card J^l * Fintype.card J^d) :=
    Nat.mul_pos pos (Nat.mul_pos (pow_pos pos _) (pow_pos pos _))
  unfold Majority
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card J))
  rw [mul_left_comm (Fintype.card J) 2]
  omega

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
