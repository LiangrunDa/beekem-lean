module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLearnTransfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

variable {X V : Type} {A B : Finset X} {C : V → Finset X} {s d n l : Nat}
    {v w : V} {t : Fin s → X}

variable {J : Type} [Fintype V] [Nonempty V] {M : V → Finset J}

abbrev Batch (J : Type) (s d : Nat) := Fin s → Fin (16*d) → J

noncomputable def train (M : V → Finset J) (t : Batch J s d) := pick (blocks M (16*d)) t

theorem train_eq {I : Type} {H : V → Finset I} {t : Batch J s d} {u : Batch I s d}
    (same : ∀ v b i, t b i ∈ M v ↔ u b i ∈ H v) : train M t = train H u := by
  apply choose_eq
  intro v b
  simp only [block_mem,same]

variable [Fintype J]

def Pass (M : V → Finset J) (s d : Nat) :=
  Fintype.card (Batch J s d) * Fintype.card J^d <
    2 * ∑ t : Batch J s d, (blocks M d (train M t)).card

theorem sufficient (pos : 0 < Fintype.card J)
    (low : 16*(16*d)*(Fintype.card J - (M v).card) ≤ Fintype.card J)
    (width : 4*(Fintype.card V+1) ≤ 2^s) : Pass M s d := by
  have h : Fintype.card (Fin (16*d) → J)*15 ≤ 16*(blocks M (16*d) v).card := by
    rw [Fintype.card_fun,Fintype.card_fin,block_card]
    have step := accurate pos (Nat.sub_le _ _) low
    rwa [Nat.sub_sub_self (card_le_univ _)] at step
  obtain ⟨B,le,use⟩ := generalize h width
  have eq : Fintype.card (Batch J s d) = Fintype.card (Fin (16*d) → J)^s :=
    (Fintype.card_fun).trans (by rw [Fintype.card_fin])
  have card : 0 < Fintype.card (Batch J s d) := by
    rw [eq,Fintype.card_fun]
    exact pow_pos (pow_pos pos _) _
  refine combine card (pow_pos pos d) (fun t ↦ (blocks M d (train M t)).card)
    (A := B) (le.trans_eq eq.symm) ?_
  intro t out
  have big : Fintype.card (Fin (16*d) → J) < 16*(blocks M (16*d) (train M t)).card :=
    use t out
  rw [Fintype.card_fun,Fintype.card_fin,block_card,mul_comm 16 d,pow_mul,pow_mul] at big
  rw [block_card]
  exact transfer big

theorem Pass.witness (yes : Pass M s d) :
    ∃ t : Batch J s d, d*(Fintype.card J - (M (train M t)).card) ≤ 2*Fintype.card J := by
  by_contra! no
  apply yes.not_ge
  rw [mul_sum]
  have never (t : Batch J s d) :
      2*(blocks M d (train M t)).card ≤ Fintype.card J^d := by
    rw [block_card]
    apply le_of_not_gt
    intro large
    apply (no t).not_ge
    apply Portions.Training.half (Nat.sub_le ..)
    rwa [Nat.sub_sub_self (card_le_univ _)]
  exact (sum_le_card_nsmul _ _ _ (fun t _ ↦ never t)).trans_eq (by rw [card_univ,smul_eq_mul])

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
