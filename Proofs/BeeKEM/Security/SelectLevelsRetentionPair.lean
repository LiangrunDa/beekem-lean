module

public import Mathlib.Combinatorics.Hall.Finite
public import Proofs.BeeKEM.Security.SelectLevelsRetentionBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing

open Finset

variable {α : Type*} {p : α → α → Prop} {T L : Finset α} {G : Finset (α × α)} {d R : Nat}

structure Matching (p : α → α → Prop) (T : Finset α) (G : Finset (α × α)) : Prop where
  left : Set.InjOn Prod.fst (G : Set (α × α))
  right : Set.InjOn Prod.snd (G : Set (α × α))
  edges : ∀ x ∈ G, x.1 ∈ T ∧ x.2 ∈ T ∧ p x.1 x.2

theorem Matching.cover (g : Matching p T G) (A B : Finset α)
    (cut : ∀ a ∈ T, ∀ b ∈ T, p a b → a ∈ A ∨ b ∈ B) :
    G.card ≤ A.card + B.card := by
  classical
  rw [← card_filter_add_card_filter_not (s := G) (fun x ↦ x.1 ∈ A)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Prod.fst _
      (g.left.mono (coe_subset.mpr (filter_subset _ G)))
    exact fun _ mem ↦ (mem_filter.mp mem).2
  apply card_le_card_of_injOn Prod.snd _
    (g.right.mono (coe_subset.mpr (filter_subset _ G)))
  intro x mem
  obtain ⟨edge,out⟩ := mem_filter.mp mem
  obtain ⟨a,b,rel⟩ := g.edges _ edge
  exact (cut _ a _ b rel).resolve_left out

variable [DecidableEq α]

theorem Matching.le_sdiff (g : Matching p T G) (trans : ∀ {a b u}, p a b → p b u → p a u)
    (clear : Clear p L) : G.card ≤ (T \ L).card := by
  classical
  let hit := fun b ↦ ∃ a ∈ L, p a b
  have le := g.cover ((T \ L).filter fun a ↦ ¬ hit a) ((T \ L).filter hit) (by
    intro a ha b hb ab
    by_cases yes : hit b
    · right
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,yes⟩
      obtain ⟨x,hx,xb⟩ := yes
      exact fun mem ↦ clear _ hx _ mem xb
    left
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun mem ↦ yes ⟨a,mem,ab⟩⟩,?_⟩
    rintro ⟨x,hx,xa⟩
    exact yes ⟨x,hx,trans xa ab⟩)
  rwa [Nat.add_comm,card_filter_add_card_filter_not] at le

omit [DecidableEq α] in
theorem Matching.size (g : Matching p T G) : G.card ≤ T.card :=
  card_le_card_of_injOn Prod.fst (fun x mem ↦ (g.edges x mem).1) g.left

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing
