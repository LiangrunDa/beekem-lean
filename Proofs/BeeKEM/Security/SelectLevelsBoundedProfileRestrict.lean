module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains required Feasible)
open Neighborhood (Coord value)

variable {E : Evidence m q h} {B M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h} {x : User m} {a : Coord m q}

def restrict (E : Evidence m q h) (B : Profile m q) : Evidence m q h where
  initial x := E.initial x && B.initial x
  row i := E.row i && decide (0 < B.keep i)
  inputs i := List.ofFn fun l : Fin (B.keep i) ↦
    if l.val+1 < B.keep i then (E.inputs i)[l.val]?.getD [] else [∅]

theorem before {l : Nat} (lt : l+1 < B.keep i) :
    ((restrict E B).inputs i)[l]? = some ((E.inputs i)[l]?.getD []) := by
  simp only [restrict,List.getElem?_ofFn,dite_eq_left (show l < B.keep i by omega),
    ite_eq_left lt]

theorem stop (pos : 0 < B.keep i) :
    ((restrict E B).inputs i)[B.keep i-1]? = some [∅] := by
  simp only [restrict,List.getElem?_ofFn,dite_eq_left (show B.keep i-1 < B.keep i by omega),
    ite_eq_right (show ¬ B.keep i-1+1 < B.keep i by omega)]

theorem bounded (ok : (restrict E B).Allows i M d) : d ≤ B.keep i := by
  by_contra! lt
  have pos := of_decide_eq_true (Bool.and_eq_true_iff.mp (ok.1 (Nat.zero_le _ |>.trans_lt lt))).2
  obtain ⟨_,bad,_⟩ := ok.2 _ _ (stop pos) (by omega) _ List.mem_cons_self
  exact Finset.notMem_empty _ bad

theorem allows_iff :
    (restrict E B).Allows i M d ↔ E.Allows i M d ∧ d ≤ B.keep i := by
  constructor
  · intro ok
    have le := bounded ok
    refine ⟨⟨fun pos ↦ (Bool.and_eq_true_iff.mp (ok.1 pos)).1,?_⟩,le⟩
    intro l ps eq lt s mem
    have found := before (E := E) (lt.trans_le le)
    rw [eq,Option.getD_some] at found
    exact ok.2 l ps found lt s mem
  rintro ⟨ok,le⟩
  refine ⟨fun pos ↦ Bool.and_eq_true_iff.mpr ⟨ok.1 pos,decide_eq_true (pos.trans_le le)⟩,?_⟩
  intro l ps eq lt s mem
  rw [before (lt.trans_le le),Option.some.injEq] at eq
  subst ps
  cases found : (E.inputs i)[l]? with
  | none => simp [found] at mem
  | some ys =>
    rw [found,Option.getD_some] at mem
    exact ok.2 l ys found lt s mem

theorem valid_iff : (restrict E B).Valid M ↔ E.Valid M ∧ Contains B M := by
  simp only [Evidence.Valid,allows_iff,TracePlan.Contains]
  constructor
  · rintro ⟨ini,rows⟩
    exact ⟨⟨fun x mem ↦ (Bool.and_eq_true_iff.mp (ini x mem)).1,fun j ↦ (rows j).1⟩,
      fun x mem ↦ (Bool.and_eq_true_iff.mp (ini x mem)).2,fun j ↦ (rows j).2⟩
  rintro ⟨⟨ini,row⟩,inits,cap⟩
  exact ⟨fun x mem ↦ Bool.and_eq_true_iff.mpr ⟨ini x mem,inits x mem⟩,fun j ↦ ⟨row j,cap j⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
