module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {α β : Type} [DecidableEq α] {s a n p B L d : Nat}
    {D T : Finset α} {H : β → Finset α}

def wins (D T : Finset α) (p s : Nat) :=
  (D.powersetCard p).filter fun J ↦ s ≤ (J ∩ T).card

theorem wins_bound (D T : Finset α) (p s : Nat) :
    (wins D T p s).card ≤ (D ∩ T).card.choose s * (D.card-s).choose (p-s) := by
  let tails := fun Z : Finset α ↦ ((D \ Z).powersetCard (p-s)).image (· ∪ Z)
  have sub : wins D T p s ⊆ ((D ∩ T).powersetCard s).biUnion tails := by
    intro J mem
    obtain ⟨inside,large⟩ := mem_filter.mp mem
    obtain ⟨le,size⟩ := mem_powersetCard.mp inside
    obtain ⟨Z,sub,num⟩ := exists_subset_card_eq large
    have left := sub.trans inter_subset_left
    refine mem_biUnion.mpr ⟨Z,mem_powersetCard.mpr
      ⟨sub.trans (inter_subset_inter le (Subset.refl _)),num⟩,
      mem_image.mpr ⟨J \ Z,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
    · intro a ha
      obtain ⟨j,out⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨le j,out⟩
    · rw [card_sdiff_of_subset left,size,num]
    exact sdiff_union_of_subset left
  apply le_trans (card_le_card sub)
  rw [← card_powersetCard]
  refine card_biUnion_le_card_mul _ _ _ fun Z mem ↦ ?_
  obtain ⟨inc,eq⟩ := mem_powersetCard.mp mem
  apply le_trans card_image_le
  rw [card_powersetCard,card_sdiff_of_subset (inc.trans inter_subset_left),eq]

theorem wins_small (pos : 0 < B) (le : 8*B*(D ∩ T).card ≤ D.card) (s : Nat) :
    2^s * (wins D T (B*s) s).card ≤ D.card.choose (B*s) := by
  have one := Nat.le_mul_of_pos_left s pos
  have bound := few_hits pos le s
  refine (Nat.mul_le_mul_left _ (wins_bound D T (B*s) s)).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos one)
  rw [Nat.choose_mul one]
  refine le_trans ?_ (Nat.mul_le_mul_right _ bound)
  exact le_of_eq (by ac_rfl)

def Share (H : β → Finset α) (D : Finset α) (B s : Nat) : Prop :=
  ∀ J ⊆ D, J.card = B*s → ∃ c, s ≤ (J ∩ H c).card

theorem share_fraction [Fintype β] (few : Fintype.card β < 2^s)
    (pos : 0 < B) (large : B*s ≤ D.card) (share : Share H D B s) :
    ∃ c, D.card < 8*B*(D ∩ H c).card := by
  classical
  by_contra! bad
  let w := fun c ↦ wins D (H c) (B*s) s
  have sub : D.powersetCard (B*s) ⊆ univ.biUnion w := by
    intro J mem
    obtain ⟨le,size⟩ := mem_powersetCard.mp mem
    obtain ⟨c,yes⟩ := share J le size
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem,yes⟩⟩
  have count := Nat.mul_le_mul_left (2^s) ((card_le_card sub).trans card_biUnion_le)
  rw [card_powersetCard,mul_sum] at count
  have le := count.trans (sum_le_sum (s := univ) fun c _ ↦ wins_small pos (bad c) s)
  rw [sum_const,smul_eq_mul,card_univ] at le
  exact (Nat.mul_lt_mul_of_pos_right few (Nat.choose_pos large)).not_ge le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
