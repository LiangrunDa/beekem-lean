module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareSplitGoal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired

open Finset
open Storage.Personal (ways ways_eq prefixes)

variable {m q L : Nat}

abbrev Problem (m q : Nat) := (Row m × Row m) × (Row q × Row q)
abbrev Draw (m q : Nat) := Order m × Order q

def cost (d : Problem m q) := fee d.1.1 d.1.2 * fee d.2.1 d.2.2

def Fits (L : Nat) (d : Problem m q) :=
  Disjoint d.1.1 d.1.2 ∧ Disjoint d.2.1 d.2.2 ∧ cost d ≤ L

def good (d : Problem m q) : Finset (Draw m q) :=
  ways d.1.1 d.1.2 ×ˢ ways d.2.1 d.2.2

def bits (m q : Nat) := m+1+(m+1)+(q+1+(q+1))+1

theorem count {d : Problem m q} (ok : Fits L d) :
    cost d * (good d).card = Fintype.card (Draw m q) := by
  rw [cost,good,card_product,mul_mul_mul_comm,ways_eq ok.1,ways_eq ok.2.1,Fintype.card_prod]

open scoped Classical in
theorem few (m q L : Nat) : Fintype.card {d : Problem m q // Fits L d} < 2^bits m q := by
  classical
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_lt ?_
  simp only [Problem,Row,User,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

theorem hit (m q L : Nat) :
    ∃ f : Fin (L * bits m q) → Draw m q, ∀ d, Fits L d → ∃ j, f j ∈ good d := by
  classical
  by_cases pos : 0 < L
  · obtain ⟨f,h⟩ := Biased.hit_all (fun d : {d : Problem m q // Fits L d} ↦ good d.val)
      (fun d ↦ (count d.property).symm.le.trans (Nat.mul_le_mul_right _ d.property.2.2))
      pos (few m q L)
    exact ⟨f,fun d ok ↦ h ⟨d,ok⟩⟩
  refine ⟨fun _ ↦ (1,1),fun d ok ↦ ?_⟩
  have hi : 0 < Fintype.card (Draw m q) := Fintype.card_pos
  rw [← count ok] at hi
  exact (pos ((Nat.pos_of_mul_pos_right hi).trans_le ok.2.2)).elim

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired
