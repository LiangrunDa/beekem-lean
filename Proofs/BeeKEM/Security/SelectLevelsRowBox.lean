module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RowBox

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good forced level want meet asProfile)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}

def roof (E : Evidence m q h) (M : Profile m q) : Profile m q :=
  ⟨E.initial,fun j ↦ E.limit j M⟩

def Inside (M N V : Profile m q) := Contains V M ∧ Contains N V

theorem reflexive (M : Profile m q) : Contains M M := ⟨fun _ ↦ id,fun _ ↦ le_rfl⟩

theorem lower_le (ok : Good E i M) : Contains (roof E M) M :=
  ⟨ok.1.1,fun j ↦ Evidence.le_limit (ok.1.2 j) (ok.2.2 j)⟩

theorem good_inside (ok : Good E i M) (within : Inside M (roof E M) V) : Good E i V := by
  obtain ⟨lo,hi⟩ := within
  have le (j) : V.keep j ≤ h := (hi.2 j).trans (E.limit_ok j M).1
  refine ⟨⟨hi.1,fun j ↦ ?_⟩,le_antisymm (le i) (ok.2.1.ge.trans (lo.2 i)),le⟩
  exact (E.limit_ok j M).2.mono (hi.2 j)
    ⟨lo.1,fun a _ ↦ (min_le_left _ _).trans (lo.2 a)⟩ le_rfl

theorem roof_good (ok : Good E i M) : Good E i (roof E M) :=
  good_inside ok ⟨lower_le ok,reflexive _⟩

def raiseRow (M N : Profile m q) (j : Slot q) :=
  {M with keep := Function.update M.keep j (N.keep j)}

theorem raiseRow_inside (le : Contains N M) (j : Slot q) : Inside M N (raiseRow M N j) := by
  refine ⟨⟨fun _ ↦ id,fun a ↦ ?_⟩,⟨le.1,fun a ↦ ?_⟩⟩
  · by_cases eq : a = j
    · subst a
      simpa only [raiseRow,Function.update_self] using le.2 j
    simp [raiseRow,eq]
  by_cases eq : a = j
  · subst a
    simp [raiseRow]
  simpa only [raiseRow,Function.update_of_ne eq] using le.2 a

theorem maximal (le : Contains N M) :
    (∀ V, Inside M N V → Good E i V) ↔ Good E i M ∧ Contains (roof E M) N := by
  constructor
  · intro all
    have ok := all N ⟨le,reflexive _⟩
    refine ⟨all M ⟨reflexive _,le⟩,ok.1.1,fun j ↦ Evidence.le_limit ?_ (ok.2.2 j)⟩
    have keep : (raiseRow M N j).keep j = N.keep j := Function.update_self ..
    have atJ := (all _ (raiseRow_inside le j)).1.2 j
    refine atJ.mono keep.ge ⟨fun _ ↦ id,?_⟩ le_rfl
    intro a before
    have ne : a ≠ j := Fin.ne_of_val_ne before.ne
    simp only [raiseRow,Function.update_of_ne ne]
    exact min_le_left _ _
  rintro ⟨ok,cap⟩ V ⟨lo,hi⟩
  exact good_inside ok ⟨lo,fun x on ↦ cap.1 x (hi.1 x on),
    fun j ↦ (hi.2 j).trans (cap.2 j)⟩

theorem roof_mono (E : Evidence m q h) (le : Contains N M) : Contains (roof E N) (roof E M) :=
  ⟨fun _ ↦ id,fun j ↦ Evidence.le_limit ((E.limit_ok j M).2.mono le_rfl
    ⟨le.1,fun a _ ↦ (min_le_left _ _).trans (le.2 a)⟩ le_rfl) (E.limit_ok j M).1⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RowBox
