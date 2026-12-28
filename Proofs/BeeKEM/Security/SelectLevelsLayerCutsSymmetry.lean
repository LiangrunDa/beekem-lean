module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

variable {α : Type} [Fintype α] {F : α → Separator.Row m} {T D : Separator.Row m}

def symmetric (F : α → Separator.Row m) :=
  ∀ σ : Order m, ∃ f : α → α, Function.Injective f ∧
    ∀ u x, x ∈ F (f u) ↔ σ x ∈ F u

def slice (F : α → Separator.Row m) (T A : Separator.Row m) :=
  univ.filter fun u ↦ T ∩ F u = A

theorem mem_slice {u : α} : u ∈ slice F T A ↔ T ∩ F u = A := by simp [slice]

theorem slice_le (sym : symmetric F) (left : A ⊆ T) (right : D ⊆ T)
    (same : D.card = A.card) : (slice F T A).card ≤ (slice F T D).card := by
  obtain ⟨σ,perm⟩ := Separator.shuffle right left same
  obtain ⟨f,inj,eq⟩ := sym σ
  apply card_le_card_of_injOn f _ inj.injOn
  intro u mem
  apply mem_slice.mpr
  ext x
  by_cases hx : x ∈ T
  · obtain ⟨live,iff⟩ := perm x hx
    rw [mem_inter,and_iff_right hx,eq,← iff,← mem_slice.mp mem,mem_inter,and_iff_right live]
  exact iff_of_false (fun both ↦ hx (mem_inter.mp both).1) fun hd ↦ hx (right hd)

theorem slice_bound (sym : symmetric F) (sub : A ⊆ T) :
    T.card.choose A.card * (slice F T A).card ≤ Fintype.card α := by
  classical
  let S := T.powersetCard A.card
  have apart : (S : Set (Separator.Row m)).PairwiseDisjoint (slice F T) := by
    intro D _ E _ ne
    exact disjoint_left.mpr fun _ l r ↦ ne ((mem_slice.mp l).symm.trans (mem_slice.mp r))
  refine le_trans ?_ (card_le_univ (S.biUnion (slice F T)))
  rw [card_biUnion apart,← card_powersetCard,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ mem ↦ slice_le sym sub (mem_powersetCard.mp mem).1
    (mem_powersetCard.mp mem).2

theorem separate_bound (sym : symmetric F) (free : Disjoint A B) :
    fee A B * (slice F (A ∪ B) A).card ≤ Fintype.card α := by
  rw [fee,← card_union_of_disjoint free]
  exact slice_bound sym subset_union_left

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
