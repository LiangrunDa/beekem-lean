module

public import Proofs.BeeKEM.PPT.Frontier.PoolFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths

open Finset

open Classical in
theorem count_eq {α β : Type} {n : Nat} (X Y : Fin n → α) (p : α → Prop) (f : α → β)
    (cond : ∀ s, (∃ i, X i = s ∨ Y i = s) → ∀ y, f y = f s → (p y ↔ p s))
    (fibers : ∀ s, (∃ i, X i = s ∨ Y i = s) →
      (univ.filter (fun i ↦ f (X i) = f s)).card =
      (univ.filter (fun i ↦ f (Y i) = f s)).card) :
    (univ.filter (fun i ↦ p (X i))).card = (univ.filter (fun i ↦ p (Y i))).card := by
  let samples := univ.image X ∪ univ.image Y
  let labels := (samples.filter p).image f
  have seen (s : α) (hs : s ∈ samples) : ∃ i, X i = s ∨ Y i = s := by
    rcases mem_union.mp hs with hx | hy
    · obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact ⟨i,.inl hi⟩
    · obtain ⟨i,_,hi⟩ := mem_image.mp hy
      exact ⟨i,.inr hi⟩
  have grouped (Z : Fin n → α) (hz : ∀ i, Z i ∈ samples) :
      (univ.filter fun i ↦ p (Z i)).card =
        ∑ b ∈ labels, (univ.filter fun i ↦ f (Z i) = b).card := by
    rw [sum_card_fiberwise_eq_card_filter univ labels (fun i ↦ f (Z i))]
    refine congrArg card (filter_congr fun i _ ↦ ⟨fun h ↦ ?_,fun h ↦ ?_⟩)
    · exact mem_image_of_mem f (mem_filter.mpr ⟨hz i,h⟩)
    · obtain ⟨s,hs,eq⟩ := mem_image.mp h
      exact (cond (Z i) (seen _ (hz i)) s eq).mp (mem_filter.mp hs).2
  rw [grouped X (fun i ↦ mem_union_left _ (mem_image_of_mem X (mem_univ i))),
    grouped Y (fun i ↦ mem_union_right _ (mem_image_of_mem Y (mem_univ i)))]
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  exact fibers s (seen s (mem_filter.mp hs).1)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Paths
