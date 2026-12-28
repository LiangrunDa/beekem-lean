module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable {M N : Profile m q} {a : Nat} {c : Address m q h}

def lengthAt (m q h a : Nat) := m+1 + ((q+1)*h + h*a)

theorem initial_lt (y : User m) :
    (code m q h (init y)).val < lengthAt m q h a := by
  change y.val < m+1 + _
  exact y.isLt.trans_le (Nat.le_add_right _ _)

theorem focus_lt (d : Fin h) :
    (code m q h (focus j d)).val < lengthAt m q h a ↔ j.val < a := by
  change m+1 + ((q+1)*h + (d.val + h*j.val)) < m+1 + ((q+1)*h + h*a) ↔ _
  rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left]
  constructor
  · intro lt
    exact lt_of_not_ge fun ge ↦ lt.not_ge ((Nat.mul_le_mul_left h ge).trans
      (Nat.le_add_left _ _))
  intro lt
  have bound := Nat.mul_le_mul_left h lt
  rw [Nat.mul_succ] at bound
  exact lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left d.isLt _) bound

theorem same_mark (eq : Agree a M N)
    (lt : (code m q h c).val < lengthAt m q h a) :
    M.leaves.mark c = N.leaves.mark c := by
  rcases c with y | ⟨j,d⟩ | ⟨j,d⟩
  · exact congrFun eq.init y
  · rfl
  change decide (0 < M.keep j) = decide (0 < N.keep j)
  rw [eq.keep _ ((focus_lt d).mp lt)]

def early (q h m a : Nat) :=
  (List.ofFn (code m q h).symm).take (lengthAt m q h a)

theorem early_iff :
    c ∈ early q h m a ↔ (code m q h c).val < lengthAt m q h a := by
  rw [early,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,eq⟩
    rw [List.getElem_take,List.getElem_ofFn] at eq
    rw [← eq,Equiv.apply_symm_apply]
    rw [List.length_take] at hi
    exact (lt_min_iff.mp hi).1
  intro lt
  refine ⟨(code m q h c).val,by
    rw [List.length_take,List.length_ofFn]
    exact lt_min lt (code m q h c).isLt,?_⟩
  rw [List.getElem_take,List.getElem_ofFn]
  exact (code m q h).symm_apply_apply c

def entry (F : Mask m q) (x : Draw P m q h) (a : Address m q h) :=
  if F.mark a then none else some (x.1 a)

def front (F : Mask m q) (x : Draw P m q h) (a : Nat) :=
  (early q h m a).filterMap (entry F x)

theorem front_eq (eq : Agree a M N) (x : Draw P m q h) :
    front M.leaves x a = front N.leaves x a := by
  exact List.filterMap_congr rfl fun c hc ↦ by rw [entry,entry,same_mark eq (early_iff.mp hc)]

theorem split_book (F : Mask m q) (x : Draw P m q h) (a : Nat) :
    ∃ tail, book F x = front F x a ++ tail := by
  let xs := List.ofFn (code m q h).symm
  refine ⟨(xs.drop (lengthAt m q h a)).filterMap (entry F x),?_⟩
  change xs.filterMap (entry F x) =
    (xs.take (lengthAt m q h a)).filterMap (entry F x) ++ _
  rw [← List.filterMap_append,List.take_append_drop]

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
