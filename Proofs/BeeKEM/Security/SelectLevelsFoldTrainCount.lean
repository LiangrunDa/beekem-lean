module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrainTickets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

namespace Training

variable {J : Type} {π : X → J} {j : J} {t : Fin l → J}

noncomputable def unseen (π : X → J) (A : Finset X) (c : X → Option V)
    (t : Fin l → J) : Finset X := by
  classical
  exact A.filter fun x ↦ ∀ i, t i ∉ sources π A c x

theorem mem_unseen :
    x ∈ unseen π A c t ↔ x ∈ A ∧ ∀ i, t i ∉ sources π A c x := by
  classical
  simp only [unseen,mem_filter]

theorem missed_sub (h : Good ok A c) (π : X → J) (t : Fin l → J) :
    missed ok A (collect π A c t) ⊆ unseen π A c t := by
  intro x m
  obtain ⟨mem,no⟩ := mem_missed.mp m
  refine mem_unseen.mpr ⟨mem,fun i yes ↦ ?_⟩
  obtain ⟨v,eq,appears⟩ := mem_sources.mp yes
  exact no ⟨v,mem_collect.mpr ⟨i,appears⟩,h.sound x mem _ eq⟩

variable [Fintype J]

noncomputable def loss (π : X → J) (A : Finset X) (c : X → Option V) (l : Nat) :=
  ∑ t : Fin l → J, (unseen π A c t).card

open scoped Classical in
theorem avoid (S : Finset J) (l : Nat) :
    (∑ t : Fin l → J, if ∀ i, t i ∉ S then 1 else 0) =
      (Fintype.card J - S.card)^l := by
  have eq : univ.filter (fun t : Fin l → J ↦ ∀ i, t i ∉ S) =
      Fintype.piFinset (fun _ : Fin l ↦ Sᶜ) := by
    ext t
    simp [Fintype.mem_piFinset]
  rw [← card_filter,eq,Fintype.card_piFinset]
  simp [Finset.card_compl]

theorem count (π : X → J) (A : Finset X) (c : X → Option V) (l : Nat) :
    loss π A c l = ∑ x ∈ A, (Fintype.card J - (sources π A c x).card)^l := by
  classical
  simp only [loss,unseen,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ avoid _ l

theorem extract (pos : 0 < Fintype.card J) (π : X → J)
    (h : Good ok A c) (load : Load π A m)
    (small : n * loss π A c l ≤ Fintype.card J * Fintype.card J^l) :
    ∃ D : Finset V, D.card ≤ l*m ∧ n * (missed ok A D).card ≤ Fintype.card J := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp pos
  have le : ∑ t : Fin l → J, n * (unseen π A c t).card ≤
      ∑ _t : Fin l → J, Fintype.card J := by
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
      mul_comm (Fintype.card J ^ l)]
    exact small
  obtain ⟨t,_,few⟩ := exists_le_of_sum_le ⟨fun _ ↦ j,mem_univ _⟩ le
  exact ⟨_,load.size c t,(Nat.mul_le_mul_left _ (card_le_card (missed_sub h π t))).trans few⟩

end Training

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
