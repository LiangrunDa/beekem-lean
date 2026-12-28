module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

variable {t : Fin s → Fin n → I}

def Pass (a : Nat) (y : Fin s → Bool → Fin n → Bool) :=
  s ≤ 2 * (univ.filter fun j ↦ a*distance (y j) ≤ 2*n).card

def checks (p : Bool → I → Bool) (a : Nat) (t : Fin s → Fin n → I) :=
  Pass a fun j ↦ sample p (t j)

theorem accurate (pos : 0 < Fintype.card I) (hn : 0 < n)
    (ok : t ∉ wins (far (sign p) a n) s) :
    (a*distance p ≤ Fintype.card I → checks p a t) ∧
    (checks p a t → a*distance p ≤ 3*Fintype.card I) := by
  classical
  constructor
  · intro low
    have high := (either (far (sign p) a n) t).resolve_left ok
    rw [mem_wins,count_eq] at high
    refine high.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro j hj
    have near := not_not.mp (mt mem_far.mpr (mem_compl.mp (mem_filter.mp hj).2))
    exact mem_filter.mpr ⟨mem_univ _,(compare pos hn near).1 low⟩
  intro pass
  by_contra bad
  apply ok
  rw [mem_wins,count_eq]
  refine pass.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,mem_far.mpr
    (fun near ↦ bad ((compare pos hn near).2 (mem_filter.mp hj).2))⟩

variable [Fintype V]

theorem uniform (P : V → Bool → I → Bool) (pos : 0 < Fintype.card I)
    (hn : 0 < n) (large : 16*a^2 ≤ n) (s : Nat) :
    ∃ B : Finset (Fin s → Fin n → I),
      2^s*B.card ≤ Fintype.card V * Fintype.card (Fin s → Fin n → I) ∧
      ∀ t ∉ B, ∀ v,
        (a*distance (P v) ≤ Fintype.card I → checks (P v) a t) ∧
        (checks (P v) a t → a*distance (P v) ≤ 3*Fintype.card I) := by
  classical
  let E := fun v ↦ wins (far (sign (P v)) a n) s
  have le (v) : 2^s*(E v).card ≤ Fintype.card (Fin n → I)^s :=
    rare (bound pos (small (P v)) hn large) s
  refine ⟨univ.biUnion E,?_,?_⟩
  · refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    exact (sum_le_card_nsmul _ _ _ (fun v _ ↦ le v)).trans_eq
      (by rw [card_univ,smul_eq_mul,Fintype.card_fun (α := Fin s),Fintype.card_fin])
  intro t out v
  exact accurate pos hn (fun h ↦ out (mem_biUnion.mpr ⟨v,mem_univ _,h⟩))

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
