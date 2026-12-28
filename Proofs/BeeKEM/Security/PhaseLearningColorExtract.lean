module

public import Proofs.BeeKEM.Security.PhaseLearningColorSignals

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord)

variable {α : Type} {m q B n d k : Nat} {S : Labeling (Fin n) m q B}

def sameAt (S : Labeling α m q B) (a b : α) : Coord m q → Bool
  | .inl _ => true
  | .inr j => sameLog (S.view a j) (S.view b j)

theorem sameAt_iff (T : Labeling α m q B) (a b : α) (c : Coord m q) :
    T.sameAt a b c = true ↔ T.site a c = T.site b c := by
  cases c with
  | inl => exact iff_of_true rfl rfl
  | inr j =>
    simp only [sameAt,sameLog_iff,site,siteOf,Sum.inr.injEq,Prod.mk.injEq,true_and,view]

def hot (S : Labeling (Fin n) m q B) (k : Nat) (c : Coord m q) :=
  (List.finRange n).any fun a ↦ !permitted k (S.trace a) c &&
    (List.finRange n).any fun b ↦ S.must b c && S.sameAt b a c

theorem hot_iff (c : Coord m q) : S.hot k c = true ↔ S.Critical k c := by
  simp only [hot,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    Bool.not_eq_true',sameAt_iff]
  constructor
  · rintro ⟨a,no,b,must,same⟩
    exact ⟨a,b,must,same,no⟩
  rintro ⟨a,b,must,same,no⟩
  exact ⟨a,no,b,must,same⟩

def pivots (S : Labeling (Fin n) m q B) (k : Nat) : List (Coord m q) :=
  (coords m q).filter (S.hot k)

theorem mem_pivots (c : Coord m q) : c ∈ S.pivots k ↔ S.Critical k c := by
  simp only [pivots,List.mem_filter,mem_coords,true_and,hot_iff]

def extract (S : Labeling (Fin n) m q B) (k d : Nat) (i : Fin d) : Coord m q :=
  ((S.pivots k)[i.val]?).getD (.inl 0)

theorem attentive_extract (few : (S.pivots k).length ≤ d) :
    S.Attentive k (S.extract k d) := by
  intro c need
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp ((mem_pivots c).mpr need)
  refine ⟨⟨i,lt.trans_le few⟩,?_⟩
  simp only [extract,List.getElem?_eq_getElem lt,eq,Option.getD_some]

theorem pivots_le {watch : Fin d → Coord m q} (ok : S.Attentive k watch) :
    (S.pivots k).length ≤ d := by
  have sub : (S.pivots k).toFinset ⊆ Finset.univ.image watch := by
    intro c mem
    obtain ⟨i,eq⟩ := ok c ((mem_pivots c).mp (List.mem_toFinset.mp mem))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  have nd : (S.pivots k).Nodup := (coords_nodup _ _).filter _
  rw [← List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem attentive_iff : (∃ watch : Fin d → Coord m q, S.Attentive k watch) ↔
    (S.pivots k).length ≤ d :=
  ⟨fun ⟨_,ok⟩ ↦ pivots_le ok,fun h ↦ ⟨_,attentive_extract h⟩⟩

theorem extracted_iff (cut : S.ConsistentCut) (few : (S.pivots k).length ≤ d) :
    (S.bySignals (S.extract k d)).check k = true ↔ S.Individual k :=
  ((S.bySignals _).check_iff k).trans ((attentive_extract few).clear_iff cut)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
