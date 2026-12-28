module

public import Proofs.BeeKEM.Security.SelectLevelsShareJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {L k : Nat} {hh : 0 < h} {i : Slot q} {t : Transcript (User m)}

theorem first_true (f : Fin L → Bool) (j : Fin L) (yes : f j = true)
    (no : ∀ a, a < j → f a ≠ true) :
    (List.finRange L).find? f = some j := by
  have len : j.val < (List.finRange L).length := by simp
  refine List.find?_eq_some_iff_getElem.mpr ⟨yes,j.val,len,?_,?_⟩
  · rw [List.getElem_finRange]
    rfl
  intro a early
  have lt : (List.finRange L)[a] < j := by rw [List.getElem_finRange]; exact early
  have bad := no _ lt
  cases eq : f ((List.finRange L)[a])
  · rfl
  exact (bad eq).elim

variable (run : RealLog q hh k t)
include run

theorem anchor_bound : (anchor t.log).value ≤ q+1 := by
  cases run with
  | mk K e f x y w B limit room _ =>
    exact Directory.anchor_actual hh K e f k x y w B limit room

theorem separate_iff (M : Profile m q) :
    M.Admitted hh k t (Evidence.separate m q h) ↔ (Evidence.byLog q h k t).Valid M := by
  cases run with
  | mk K e f x y w B limit room inj =>
    rw [Evidence.byLog_eq inj,Mixed.same_eq inj]
    exact Profile.admitted_iff_valid hh M k K e f x y w B limit room (.of_injective inj)

theorem first_valid (F : Fin L → Profile m q) (j : Fin L)
    (yes : (Evidence.byLog q h k t).Valid (F j))
    (no : ∀ a, a < j → ¬ (Evidence.byLog q h k t).Valid (F a)) :
    (search hh k F (Mixed.models m q h) t).value = some j := by
  rw [search_value _ _ _ _ _ (anchor_bound run)]
  apply first_true
  · exact (passes_iff ..).mpr fun _ ↦ (separate_iff run _).mpr yes
  intro a early hit
  exact no a early ((separate_iff run _).mp ((passes_iff ..).mp hit 0))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
