module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsProof

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

def active (T : Finset (Slot q)) (M : Profile m q) :=
  T.filter fun j ↦ 0 < M.keep j

def refused (T : Finset (Slot q)) (E : Evidence m q h) :=
  T.filter fun j ↦ E.row j = false

def high (T : Finset (Slot q)) (M : Profile m q) :=
  T.filter fun j ↦ 1 < M.keep j

def dual (E : Evidence m q h) (T : Finset (Slot q)) (M : Profile m q) :=
  Separator.fee (must M) (avoid E) * Separator.fee (active T M) (refused T E)

theorem limit_pos (hh : 0 < h) : 0 < E.limit j M ↔ E.row j = true := by
  refine ⟨(E.limit_ok j M).2.1,fun on ↦ ?_⟩
  exact Evidence.le_limit ⟨fun _ ↦ on,fun _ _ _ lt ↦ by omega⟩ hh

theorem first_upper (hh : 0 < h) :
    upperRows T (roof E M) ⟨0,hh⟩ = refused T E := by
  ext j
  refine Iff.trans mem_filter (Iff.trans (and_congr_right fun _ ↦ ?_) mem_filter.symm)
  change E.limit j M < 0+1 ↔ E.row j = false
  rw [← Bool.not_eq_true,← limit_pos (M := M) hh,Nat.lt_succ_iff,not_lt]

theorem first_lower (hh : 0 < h) :
    lowerRows T M.keep ⟨0,hh⟩ ⊆ active T M := by
  intro j mem
  obtain ⟨live,eq⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨live,eq.ge⟩

theorem active_free (good : Good E i M) : Disjoint (active T M) (refused T E) :=
  disjoint_left.mpr fun j old bad ↦ Bool.noConfusion
    (((good.1.2 j).1 (mem_filter.mp old).2).symm.trans (mem_filter.mp bad).2)

theorem high_sum (hh : 0 < h) (cap : ∀ j, M.keep j ≤ h) :
    ∑ d ∈ univ.erase (⟨0,hh⟩ : Fin h), (lowerRows T M.keep d).card = (high T M).card := by
  let Z := univ.erase (⟨0,hh⟩ : Fin h)
  have apart : (Z : Set (Fin h)).PairwiseDisjoint (lowerRows T M.keep) := by
    intro l _ r _ ne
    exact disjoint_left.mpr fun _ a b ↦ ne (Fin.ext (Nat.succ.inj
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)))
  rw [← card_biUnion apart]
  congr 1
  ext j
  rw [mem_biUnion,high,mem_filter]
  constructor
  · rintro ⟨d,mem,on⟩
    obtain ⟨live,eq⟩ := mem_filter.mp on
    have pos : d.val ≠ 0 := fun hz ↦ (mem_erase.mp mem).1 (Fin.ext hz)
    exact ⟨live,by rw [eq]; omega⟩
  rintro ⟨live,lt⟩
  have le := cap j
  exact ⟨⟨M.keep j - 1,by omega⟩,
    mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; omega),mem_univ _⟩,
    mem_filter.mpr ⟨live,by simp; omega⟩⟩

theorem fee_mono {A A' B B' : Separator.Row m} (left : A ⊆ A') (right : B ⊆ B') :
    Separator.fee A B ≤ Separator.fee A' B' := by
  have a := card_le_card left
  have b := card_le_card right
  refine (Nat.choose_le_choose A.card (Nat.add_le_add_left b A.card)).trans ?_
  rw [Separator.fee,show (A.card+B'.card).choose A.card = (A.card+B'.card).choose B'.card from
    Nat.choose_symm_add,show (A'.card+B'.card).choose A'.card = (A'.card+B'.card).choose B'.card from
    Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (Nat.add_le_add_right a _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
