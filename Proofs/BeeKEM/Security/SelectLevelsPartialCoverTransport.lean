module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {α β : Type} [DecidableEq α] {s a n p B L d : Nat}
    {D T : Finset α} {H : β → Finset α}

variable {X : Type} {P : X → Prop} {rel : β → X → Prop} {label : X → α}

def Batch (P : X → Prop) (rel : β → X → Prop) (B s : Nat) : Prop :=
  ∀ J : Finset X, (∀ x ∈ J, P x) → J.card = B*s →
    ∃ c, ∃ K ⊆ J, s ≤ K.card ∧ ∀ x ∈ K, rel c x

def Directory (P : X → Prop) (rel : β → X → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → β, ∀ x, P x → ∃ j, rel (f j) x

theorem transport (align : ∀ c x, label x ∈ H c ↔ rel c x)
    (seen : ∀ a ∈ D, ∃ x, P x ∧ label x = a) (all : Batch P rel B s) :
    Share H D B s := by
  classical
  intro J sub size
  choose f ok eq using fun a : J ↦ seen a (sub a.property)
  have inj : Function.Injective f :=
    fun a b same ↦ Subtype.ext ((eq a).symm.trans ((congrArg label same).trans (eq b)))
  have count : (univ.image f).card = B*s := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,size]
  have inside : ∀ x ∈ univ.image f, P x := by
    intro x mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    exact ok a
  obtain ⟨c,K,inc,num,good⟩ := all _ inside count
  refine ⟨c,num.trans (card_le_card_of_injOn label ?_ ?_)⟩
  · intro x mem
    obtain ⟨a,_,rfl⟩ := mem_image.mp (inc mem)
    exact mem_inter.mpr ⟨(eq a).symm ▸ a.property,(align _ _).mpr (good _ mem)⟩
  intro x hx y hy same
  obtain ⟨a,_,rfl⟩ := mem_image.mp (inc hx)
  obtain ⟨b,_,rfl⟩ := mem_image.mp (inc hy)
  exact congrArg f (Subtype.ext ((eq a).symm.trans (same.trans (eq b))))

theorem enumerate [Nonempty β] (C : Finset β) (le : C.card ≤ n) :
    ∃ f : Fin n → β, ∀ c ∈ C, ∃ j, f j = c := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin n)
    (by simpa only [Fintype.card_coe,Fintype.card_fin] using le)
  let f := Function.extend e (Subtype.val : C → β) (fun _ ↦ Classical.arbitrary β)
  exact ⟨f,fun c mem ↦ ⟨e ⟨c,mem⟩,e.injective.extend_apply _ _ _⟩⟩

theorem directory [Fintype α] [Fintype β] [Nonempty β]
    (few : Fintype.card β < 2^s) (small : Fintype.card α < 2^d) (pos : 0 < B)
    (size : 0 < s) (align : ∀ c x, label x ∈ H c ↔ rel c x)
    (ok : ∀ x, P x → ∃ c, rel c x) (all : Batch P rel B s) :
    Directory P rel (bound B s d) := by
  classical
  let D := univ.filter fun a ↦ ∃ x, P x ∧ label x = a
  have seen : ∀ a ∈ D, ∃ x, P x ∧ label x = a := fun _ mem ↦ (mem_filter.mp mem).2
  have individual : Individual H D := by
    intro a mem
    obtain ⟨x,yes,rfl⟩ := seen _ mem
    obtain ⟨c,good⟩ := ok _ yes
    exact ⟨_,(align c x).mpr good⟩
  obtain ⟨C,le,cover⟩ := to_cover few ((card_le_univ D).trans_lt small) pos size individual
    (transport align seen all)
  obtain ⟨f,hit⟩ := enumerate C le
  refine ⟨f,fun x yes ↦ ?_⟩
  obtain ⟨c,mem,covered⟩ := mem_biUnion.mp (cover (mem_filter.mpr ⟨mem_univ _,x,yes,rfl⟩))
  obtain ⟨j,rfl⟩ := hit c mem
  exact ⟨j,(align _ _).mp covered⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
