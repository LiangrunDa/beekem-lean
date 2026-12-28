module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainPower

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

variable [Fintype J]

def length (m n e : Nat) := (e*m)*(2*n*m)

theorem frequent (w : Load π A m) (me : 0 < m) (pos : 0 < e)
    (enough : length m n e ≤ l) (mem : x ∈ A) (out : x ∉ tail c A (Fintype.card J/e)) :
    2*n*m*(Fintype.card J - (sources π A c x).card)^l ≤ Fintype.card J^l := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos me)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (enough.trans (Nat.le_succ l))).trans (high w pos mem out l)

theorem outside (w : Load π A m) (me : 0 < m) (pos : 0 < e)
    (enough : length m n e ≤ l) (c : X → Option V) [DecidableEq X] :
    2*n*(∑ x ∈ A \ tail c A (Fintype.card J/e),
      (Fintype.card J - (sources π A c x).card)^l) ≤ Fintype.card J * Fintype.card J^l := by
  apply Nat.le_of_mul_le_mul_left _ me
  rw [← mul_assoc,mul_comm m,mul_sum]
  refine (sum_le_card_nsmul _ _ (Fintype.card J^l) ?_).trans ?_
  · exact fun x h ↦ frequent w me pos enough (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  rw [smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans w.total)

theorem estimate (w : Load π A m) (me : 0 < m) (pos : 0 < e)
    (enough : length m n e ≤ l) (low : 2*n*(tail c A (Fintype.card J/e)).card ≤ Fintype.card J) :
    n * loss π A c l ≤ Fintype.card J * Fintype.card J^l := by
  classical
  let T := tail c A (Fintype.card J/e)
  let price := fun x ↦ (Fintype.card J - (sources π A c x).card)^l
  have sub : T ⊆ A := fun _ h ↦ (mem_tail.mp h).1
  have small : ∑ x ∈ T, price x ≤ T.card * Fintype.card J^l := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ _ ↦ Nat.pow_le_pow_left (Nat.sub_le ..) _
  have one : 2*n*(∑ x ∈ T, price x) ≤ Fintype.card J * Fintype.card J^l := by
    exact (Nat.mul_le_mul_left _ small).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ low)
  have two : 2*n*(∑ x ∈ A \ T, price x) ≤ Fintype.card J * Fintype.card J^l :=
    outside w me pos enough c
  rw [count,← sum_sdiff sub,mul_add]
  rw [mul_assoc] at one two
  change n*(∑ x ∈ A \ T, price x) + n*(∑ x ∈ T, price x) ≤ _
  omega

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
