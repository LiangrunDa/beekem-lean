module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionPair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing

open Finset

variable {α : Type*} {p : α → α → Prop} {T L : Finset α} {G : Finset (α × α)} {d R : Nat}

variable [DecidableEq α] [DecidableRel p]

def offers (p : α → α → Prop) [DecidableRel p] (T : Finset α) (d : Nat) (a : T) :
    Finset (α ⊕ Fin d) :=
  (T.filter (p a.val)).disjSum univ

variable (s : Finset T)

theorem outside_clear (d : Nat) :
    Clear p (s.image Subtype.val \ (s.biUnion (offers p T d)).toLeft) := by
  intro a ha b hb edge
  obtain ⟨inside,_⟩ := mem_sdiff.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp inside
  obtain ⟨others,out⟩ := mem_sdiff.mp hb
  obtain ⟨y,_,rfl⟩ := mem_image.mp others
  exact out (mem_toLeft.mpr (mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr
    (mem_filter.mpr ⟨y.property,edge⟩)⟩))

theorem hall (upper : ∀ L ⊆ T, Clear p L → L.card ≤ d) :
    s.card ≤ (s.biUnion (offers p T d)).card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact Nat.zero_le _
  let U := s.biUnion (offers p T d)
  let L := s.image Subtype.val
  have sub : L \ U.toLeft ⊆ T := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hb).1
    exact x.property
  have bound := upper _ sub (outside_clear s d)
  have all : U.toRight = univ := by
    apply eq_univ_of_forall
    exact fun j ↦ mem_toRight.mpr (mem_biUnion.mpr
      ⟨a,ha,inr_mem_disjSum.mpr (mem_univ j)⟩)
  have split : U.toLeft.card + d = U.card := by
    simpa only [all,card_univ,Fintype.card_fin] using
      (card_toLeft_add_card_toRight (u := U))
  have size : L.card = s.card := card_image_of_injective _ Subtype.val_injective
  rw [← size]
  exact (card_le_card_sdiff_add_card (t := U.toLeft)).trans
    ((Nat.add_le_add_right bound _).trans_eq ((Nat.add_comm ..).trans split))

theorem assignment (upper : ∀ L ⊆ T, Clear p L → L.card ≤ d) :
    ∃ f : T → α ⊕ Fin d, Function.Injective f ∧ ∀ x, f x ∈ offers p T d x :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' (offers p T d)).mp
    (fun s ↦ hall s upper)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing
