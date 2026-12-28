module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsPermutation

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

variable {α : Type} [Fintype α] {F : α → Separator.Row m} {G : α → Separator.Row q}
    {S T : Separator.Row m} {C D V W : Separator.Row q}

def joint (F : α → Separator.Row m) (G : α → Separator.Row q) :=
  ∀ (σ : Order m) (τ : Order q), ∃ g : α → α, Function.Injective g ∧
    (∀ u x, x ∈ F (g u) ↔ σ x ∈ F u) ∧ (∀ u j, j ∈ G (g u) ↔ τ j ∈ G u)

def traces (F : α → Separator.Row m) (G : α → Separator.Row q)
    (T : Separator.Row m) (W : Separator.Row q) (z : Separator.Row m × Separator.Row q) :=
  univ.filter fun u ↦ (T ∩ F u,W ∩ G u) = z

theorem mem_traces {z : Separator.Row m × Separator.Row q} {u : α} :
    u ∈ traces F G T W z ↔ (T ∩ F u,W ∩ G u) = z := by simp [traces]

theorem trace_le (sym : joint F G) (sub : A ⊆ T) (row : C ⊆ W)
    (l : S ∈ T.powersetCard A.card) (r : V ∈ W.powersetCard C.card) :
    (traces F G T W (A,C)).card ≤ (traces F G T W (S,V)).card := by
  obtain ⟨i,e⟩ := mem_powersetCard.mp l
  obtain ⟨j,t⟩ := mem_powersetCard.mp r
  obtain ⟨σ,hσ⟩ := Separator.shuffle i sub e
  obtain ⟨τ,hτ⟩ := Separator.shuffle j row t
  obtain ⟨g,inj,left,right⟩ := sym σ τ
  apply card_le_card_of_injOn g _ inj.injOn
  intro u mem
  obtain ⟨a,b⟩ := Prod.mk.inj (mem_traces.mp mem)
  apply mem_traces.mpr
  apply Prod.ext
  · change T ∩ F (g u) = S
    ext x
    by_cases hx : x ∈ T
    · obtain ⟨live,iff⟩ := hσ x hx
      rw [mem_inter,and_iff_right hx,left,← iff,← a,mem_inter,and_iff_right live]
    exact iff_of_false (fun both ↦ hx (mem_inter.mp both).1) fun hd ↦ hx (i hd)
  change W ∩ G (g u) = V
  ext x
  by_cases hx : x ∈ W
  · obtain ⟨live,iff⟩ := hτ x hx
    rw [mem_inter,and_iff_right hx,right,← iff,← b,mem_inter,and_iff_right live]
  exact iff_of_false (fun both ↦ hx (mem_inter.mp both).1) fun hd ↦ hx (j hd)

theorem joint_bound (sym : joint F G) (left : Disjoint A B) (right : Disjoint C D) :
    fee A B * fee C D * (traces F G (A ∪ B) (C ∪ D) (A,C)).card ≤ Fintype.card α := by
  classical
  let P := (A ∪ B).powersetCard A.card ×ˢ (C ∪ D).powersetCard C.card
  let H := traces F G (A ∪ B) (C ∪ D)
  have apart : (P : Set _).PairwiseDisjoint H := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ l r ↦ ne ((mem_traces.mp l).symm.trans (mem_traces.mp r))
  have eq : P.card = fee A B * fee C D := by
    rw [card_product,card_powersetCard,card_powersetCard,card_union_of_disjoint left,
      card_union_of_disjoint right]
    rfl
  refine le_trans ?_ (card_le_univ (P.biUnion H))
  rw [card_biUnion apart,← eq,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨s,v⟩ mem
  exact trace_le sym subset_union_left subset_union_left
    (mem_product.mp mem).1 (mem_product.mp mem).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
