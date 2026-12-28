module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

theorem first_two (r s l : Nat) :
    s^(l+1) + (l+1)*r*s^l ≤ (s+r)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      _ ≤ (s^(l+1) + (l+1)*r*s^l) * (s+r) := by
        rw [pow_succ s (l+1),pow_succ s l]
        nlinarith [Nat.zero_le ((l+1)*r*s^l*r)]
      _ ≤ _ := by
        rw [pow_succ (s+r) (l+1)]
        exact Nat.mul_le_mul_right _ ih

theorem one_hit (n r l : Nat) (le : r ≤ n) :
    (l+1)*r*(n-r)^l ≤ n^(l+1) := by
  have h := first_two r (n-r) l
  rw [Nat.sub_add_cancel le] at h
  exact (Nat.le_add_left _ _).trans h

theorem bound_power {r d : Nat} (le : r ≤ n) (big : n < d*r) (l : Nat) :
    (l+1)*(n-r)^l ≤ d*n^l := by
  have pos : 0 < n := by
    by_contra! no
    have eq : r = 0 := by omega
    simp [eq] at big
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (l+1)*(n-r)^l * (d*r) := Nat.mul_le_mul_left _ big.le
    _ = d*((l+1)*r*(n-r)^l) := by ac_rfl
    _ ≤ d*n^(l+1) := Nat.mul_le_mul_left _ (one_hit _ _ _ le)
    _ = _ := by rw [pow_succ,mul_assoc]

variable [Fintype J]

theorem often (w : Load π A m) (pos : 0 < e)
    (mem : x ∈ A) (out : x ∉ tail c A (Fintype.card J/e)) :
    Fintype.card J < e*m*(sources π A c x).card := by
  have no : ¬ ∀ v, c x = some v → (group c A v).card ≤ Fintype.card J/e :=
    fun small ↦ out (mem_tail.mpr ⟨mem,small⟩)
  push Not at no
  obtain ⟨v,eq,big⟩ := no
  have gt := (Nat.div_lt_iff_lt_mul pos).mp (big.trans_le (w.source_count eq))
  rwa [mul_assoc,mul_comm e]

theorem high (w : Load π A m) (pos : 0 < e)
    (mem : x ∈ A) (out : x ∉ tail c A (Fintype.card J/e)) (l : Nat) :
    (l+1)*(Fintype.card J - (sources π A c x).card)^l ≤ e*m*Fintype.card J^l :=
  bound_power (card_le_univ _) (often w pos mem out) l

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
