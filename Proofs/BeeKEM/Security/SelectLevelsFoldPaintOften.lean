module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLearnWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

variable [Fintype X]

noncomputable def trainable (C : V → Finset X) (s : Nat) : Finset (Fin s → X) := by
  classical
  exact univ.filter fun t ↦ ∃ v, t ∈ wins (C v) s

theorem mem_trainable : t ∈ trainable C s ↔ ∃ v, t ∈ wins (C v) s := by
  classical
  simp only [trainable,mem_filter,mem_univ,true_and]

def Often (C : V → Finset X) (s : Nat) :=
  Fintype.card (Fin s → X) < 2*(trainable C s).card

theorem of_likely (pos : 0 < Fintype.card X) (ok : Fintype.card X * 15 ≤ 16*(C v).card)
    (large : 4 ≤ 2^s) : Often C s := by
  classical
  have low : 16*((C v)ᶜ).card ≤ Fintype.card X := by
    rw [card_compl]
    omega
  have bound := (Nat.mul_le_mul_right _ large).trans (rare low s)
  have sub : (trainable C s)ᶜ ⊆ wins (C v)ᶜ s := by
    intro t m
    exact (either (C v) t).resolve_left (fun h ↦ mem_compl.mp m (mem_trainable.mpr ⟨v,h⟩))
  have le := (Nat.mul_le_mul_left _ (card_le_card sub)).trans bound
  rw [card_compl,Fintype.card_fun,Fintype.card_fin] at le
  rw [Often,Fintype.card_fun,Fintype.card_fin]
  have h := pow_pos pos s
  omega

theorem Often.likely [Fintype V] (yes : Often C s)
    (large : 2*Fintype.card V ≤ 2^s) :
    ∃ v, Fintype.card X < 16*(C v).card := by
  obtain ⟨B,le,step⟩ := Empirical.union C s
  have sub : ¬ trainable C s ⊆ B := by
    intro inc
    have high : 0 < Fintype.card V := by
      obtain ⟨_,m⟩ := card_pos.mp (show 0 < (trainable C s).card by unfold Often at yes; omega)
      obtain ⟨v,_⟩ := mem_trainable.mp m
      exact Fintype.card_pos_iff.mpr ⟨v⟩
    apply yes.not_ge
    rw [Fintype.card_fun,Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_left _ high
    rw [← mul_assoc,mul_comm _ 2]
    exact (Nat.mul_le_mul large (card_le_card inc)).trans le
  obtain ⟨t,m,out⟩ := not_subset.mp sub
  obtain ⟨v,h⟩ := mem_trainable.mp m
  exact ⟨v,step t out v h⟩

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
