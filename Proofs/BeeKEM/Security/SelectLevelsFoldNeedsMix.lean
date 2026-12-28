module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsPair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Finset
open Storage (rows due due_iff)
open TracePlan (required)
variable {a b : Slot q} {x y : User m} {B : Storage.Table m q}
    {M : Profile m (Reserve.big m q)} {N L : Nat}

variable {C : Storage.Table m q} {s : Finset (Slot q)}
    {F : Fin N → Storage.Table m q}

noncomputable def blend (B C : Storage.Table m q) (i : Slot q) (L : Nat)
    (j : Fin (FilterBook.count q L)) :=
  preset (pick B C (FilterBook.book q L j)) i

theorem blend_iff (pos : 0 < h) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ j, Works (blend B C i L j) h k i t) ↔
    ¬ Locked h k i t ∧ Separator.Separates (Separator.list q L)
      (errors B h k i t) (errors C h k i t) := by
  constructor
  · rintro ⟨j,yes⟩
    exact ⟨yes.opened pos,FilterBook.book q L j,((Separator.list q L).equivFin.symm j).property,
      pick_iff.mp ((preset_iff pos log hit).mp yes).2⟩
  rintro ⟨clear,s,mem,ok⟩
  obtain ⟨j,rfl⟩ := FilterBook.in_book mem
  exact ⟨j,(preset_iff pos log hit).mpr ⟨((open_iff pos).mp clear).1,pick_iff.mpr ok⟩⟩

noncomputable def mix (F : Fin N → Storage.Table m q) (i : Slot q) (L : Nat)
    (j : Fin (N*N * FilterBook.count q L)) :=
  let p := finProdFinEquiv.symm j
  let r := finProdFinEquiv.symm p.1
  blend (F r.1) (F r.2) i L p.2

theorem mix_iff (pos : 0 < h) (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ j, Works (mix F i L j) h k i t) ↔
      ¬ Locked h k i t ∧ ∃ u v, Separator.Separates (Separator.list q L)
        (errors (F u) h k i t) (errors (F v) h k i t) := by
  constructor
  · rintro ⟨j,yes⟩
    let p := finProdFinEquiv.symm j
    let r := finProdFinEquiv.symm p.1
    exact ⟨yes.opened pos,r.1,r.2,
      ((blend_iff pos log hit).mp ⟨p.2,yes⟩).2⟩
  rintro ⟨clear,u,v,ok⟩
  obtain ⟨j,yes⟩ := (blend_iff pos log hit).mpr ⟨clear,ok⟩
  exact ⟨finProdFinEquiv (finProdFinEquiv (u,v),j),by
    simpa only [mix,Equiv.symm_apply_apply] using yes⟩

def Heavy (F : Fin N → Storage.Table m q) (h L k : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  ∀ u v, Disjoint (errors (F u) h k i t) (errors (F v) h k i t) →
    L < Separator.fee (errors (F u) h k i t) (errors (F v) h k i t)

theorem expensive (pos : 0 < h) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) (clear : ¬ Locked h k i t)
    (none : ¬ ∃ j, Works (mix F i L j) h k i t) :
    Heavy F h L k i t :=
  fun u v free ↦ lt_of_not_ge fun cheap ↦ none ((mix_iff pos log hit).mpr
    ⟨clear,u,v,Separator.all q L _ _ free cheap⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
