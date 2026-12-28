module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsSymmetry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

theorem perm_ext (σ : Order m) :
    ∃ τ : Order (m+1), (∀ x : User m, τ x.castSucc = (σ x).castSucc) ∧
      τ (marker m) = marker m := by
  classical
  let e := Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective (m+1))
  refine ⟨σ.extendDomain e,fun x ↦ σ.extendDomain_apply_image e x,?_⟩
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨x,eq⟩
  exact Fin.castSucc_ne_last x eq

theorem pick_symmetric (m : Nat) : symmetric (pick (m := m)) := by
  intro σ
  obtain ⟨τ,act,fixed⟩ := perm_ext σ
  refine ⟨fun u ↦ (u.1,τ.trans u.2),?_,?_⟩
  · rintro ⟨a,p⟩ ⟨b,r⟩ eq
    obtain ⟨ab,same⟩ := Prod.mk.inj eq
    refine Prod.ext ab ?_
    apply Equiv.ext
    intro x
    obtain ⟨u,rfl⟩ := τ.surjective x
    exact DFunLike.congr_fun same u
  rintro ⟨a,p⟩ x
  simp only [pick,cut,Equiv.trans_apply,act,fixed]
  split
  · simp
  split <;> simp

def positiveRows (v : Stack q h) :=
  univ.filter fun j : Slot q ↦ 0 < highest v j

theorem mem_positive {v : Stack q h} {j : Slot q} :
    j ∈ positiveRows v ↔ ∃ d, j ∈ pick (v d) := by
  rw [positiveRows,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro pos
    by_contra none
    have empty : levels v j = ∅ := eq_empty_of_forall_notMem
      fun d mem ↦ none ⟨d,(mem_filter.mp mem).2⟩
    simp [highest,empty] at pos
  rintro ⟨d,mem⟩
  exact (Nat.succ_pos _).trans_le (at_least mem)

theorem positive_symmetric (q h : Nat) : symmetric (positiveRows (q := q) (h := h)) := by
  intro σ
  obtain ⟨f,inj,eq⟩ := pick_symmetric q σ
  refine ⟨fun v d ↦ f (v d),?_,?_⟩
  · exact fun u v same ↦ funext fun d ↦ inj (congrFun same d)
  intro u x
  exact mem_positive.trans ((exists_congr fun d ↦ eq (u d) x).trans mem_positive.symm)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
