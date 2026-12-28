module

public import Proofs.BeeKEM.Security.SelectLevelsSeparatorOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {T A B D : Row m} {p r : Order m} {a b L : Nat}

def orders (T A : Row m) : Finset (Order m) :=
  univ.filter fun p ↦ ∃ k : Fin (m+2), T ∩ first p k.val = A

theorem mem_orders : p ∈ orders T A ↔ ∃ k : Fin (m+2), T ∩ first p k.val = A := by
  simp only [orders,mem_filter,mem_univ,true_and]

theorem orders_le (left : A ⊆ T) (right : D ⊆ T) (same : A.card = D.card) :
    (orders T D).card ≤ (orders T A).card := by
  obtain ⟨σ,use⟩ := shuffle left right same
  refine card_le_card_of_injOn (fun p ↦ σ.trans p) ?_ ?_
  · intro p hit
    obtain ⟨k,eq⟩ := mem_orders.mp hit
    apply mem_orders.mpr
    refine ⟨k,?_⟩
    ext x
    by_cases hx : x ∈ T
    · obtain ⟨mem,test⟩ := use x hx
      rw [mem_inter,and_iff_right hx,← test,← eq,mem_inter,and_iff_right mem,mem_first,mem_first]
      rfl
    exact iff_of_false (fun h ↦ hx (mem_inter.mp h).1) (fun h ↦ hx (left h))
  intro p _ r _ eq
  apply Equiv.ext
  intro u
  obtain ⟨x,rfl⟩ := σ.surjective u
  exact DFunLike.congr_fun eq x

theorem indistinguishable (left : A ⊆ T) (right : D ⊆ T) (same : A.card = D.card) :
    (orders T A).card = (orders T D).card :=
  le_antisymm (orders_le right left same.symm) (orders_le left right same)

theorem unique (x : p ∈ orders T A) (y : p ∈ orders T D) (same : A.card = D.card) : A = D := by
  obtain ⟨k,rfl⟩ := mem_orders.mp x
  obtain ⟨l,rfl⟩ := mem_orders.mp y
  have mono {a b : Nat} (le : a ≤ b) : T ∩ first p a ⊆ T ∩ first p b :=
    inter_subset_inter (Subset.refl _) (fun _ h ↦ mem_first.mpr ((mem_first.mp h).trans_le le))
  rcases le_total k.val l.val with le|le
  · exact eq_of_subset_of_card_le (mono le) same.ge
  exact (eq_of_subset_of_card_le (mono le) same.le).symm

theorem count (sub : A ⊆ T) :
    T.card.choose A.card * (orders T A).card = Fintype.card (Order m) := by
  let S := T.powersetCard A.card
  have cover : S.biUnion (orders T) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨k,eq⟩ := rank p (card_le_card sub)
    exact mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨inter_subset_left,eq⟩,mem_orders.mpr ⟨k,rfl⟩⟩
  have apart : (S : Set (Row m)).PairwiseDisjoint (orders T) := by
    intro D hD E hE ne
    exact disjoint_left.mpr fun _ l r ↦ ne (unique l r
      ((mem_powersetCard.mp hD).2.trans (mem_powersetCard.mp hE).2.symm))
  rw [← card_univ,← cover,card_biUnion apart]
  calc
    _ = ∑ _ ∈ S, (orders T A).card := by
      simp only [sum_const,smul_eq_mul,S,card_powersetCard]
    _ = _ := sum_congr rfl fun D mem ↦ indistinguishable sub (mem_powersetCard.mp mem).1
      (mem_powersetCard.mp mem).2.symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator
