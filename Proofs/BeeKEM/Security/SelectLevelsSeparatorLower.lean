module

public import Proofs.BeeKEM.Security.SelectLevelsSeparatorUpper

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {T A B D : Row m} {p r : Order m} {a b L : Nat}

variable {S : Finset (Row m)}

theorem lower (cover : ∀ A ∈ T.powersetCard a, Separates S A (T \ A)) :
    T.card.choose a ≤ S.card := by
  have sub : T.powersetCard a ⊆ S.image (fun V ↦ T ∩ V) := by
    intro A mem
    obtain ⟨V,hV,inc,ok⟩ := cover A mem
    refine mem_image.mpr ⟨V,hV,?_⟩
    ext u
    constructor
    · intro both
      obtain ⟨hu,hv⟩ := mem_inter.mp both
      exact by_contra fun bad ↦ disjoint_left.mp ok hv (mem_sdiff.mpr ⟨hu,bad⟩)
    exact fun hu ↦ mem_inter.mpr ⟨(mem_powersetCard.mp mem).1 hu,inc hu⟩
  rw [← card_powersetCard]
  exact (card_le_card sub).trans card_image_le

theorem Universal.lower (cover : Universal S L) (free : Disjoint A B) (small : fee A B ≤ L) :
    fee A B ≤ S.card := by
  let T := A ∪ B
  have size : T.card = A.card + B.card := card_union_of_disjoint free
  rw [fee,← size]
  apply Separator.lower
  intro D mem
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp mem
  apply cover D (T \ D) (disjoint_left.mpr fun _ on bad ↦ (mem_sdiff.mp bad).2 on)
  rwa [fee,card_sdiff_of_subset sub,size,eq,Nat.add_sub_cancel_left]

open Names
open TracePlan

variable {α : Type} [Fintype α] {i : Slot q} {hh : 0 < h} {R : Region m}

theorem actual_lower (real : Real hh i R) (book : Directory h i R α)
    (splits : ∀ A ∈ T.powersetCard a, ∃ k t, R k t ∧ Regular i t ∧
      A ⊆ untouched i t ∧ T \ A ⊆ LeafChoice.blocked k t) :
    T.card.choose a ≤ Fintype.card α := by
  obtain ⟨d,serves⟩ := book
  let row (j : α) := univ.filter fun u ↦ (d j).1 u = true
  refine (lower (S := univ.image row) ?_).trans (card_image_le.trans (card_univ.le))
  intro A mem
  obtain ⟨k,t,ht,reg,inc,out⟩ := splits A mem
  obtain ⟨j,ok⟩ := serves k t ht
  obtain ⟨run,hit⟩ := real k t ht
  have safe := forced (hh := hh) ok (Replay.Mixed.deep i (d j)).ge
  refine ⟨row j,mem_image_of_mem _ (mem_univ _),fun u hu ↦ mem_filter.mpr ⟨mem_univ _,
    safe.1 u ((Names.initial_iff run hit reg).mpr (inc hu))⟩,?_⟩
  exact disjoint_left.mpr fun u hu bad ↦ (permits_iff.mp
    (safe.2 u (mem_filter.mp hu).2)) (out bad)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator
