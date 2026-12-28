module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

variable {a : Nat} {x : Draw P m q h} {p : P.PK} {M N : Profile m q}

def Found (F : Mask m q) (x : Draw P m q h) (a : Nat) (p : P.PK) : Prop :=
  ∃ c, (code m q h c).val < lengthAt m q h a ∧ F.mark c = false ∧ table x c = p

theorem Found.recognized (hit : Found F x a p) : known (book F x) p = true := by
  obtain ⟨c,_,free,key⟩ := hit
  exact recognizes F x ⟨c,free,key⟩

theorem Found.transfer (hit : Found M.leaves x a p) (eq : Agree a M N) :
    Found N.leaves x a p := by
  obtain ⟨c,lt,free,key⟩ := hit
  exact ⟨c,lt,(same_mark eq lt).symm.trans free,key⟩

theorem Found.lookup (hit : Found M.leaves x a p) (eq : Agree a M N) (fill : P.SK) :
    Select.lookup fill (book M.leaves x) p = Select.lookup fill (book N.leaves x) p := by
  obtain ⟨left,l⟩ := split_book M.leaves x a
  obtain ⟨right,r⟩ := split_book N.leaves x a
  unfold Select.lookup
  rw [l,r,← front_eq eq,List.find?_append,List.find?_append]
  cases val : (front M.leaves x a).find? (fun y ↦ decide (y.1 = p)) with
  | some => rfl
  | none =>
    obtain ⟨c,lt,free,key⟩ := hit
    have mem : x.1 c ∈ front M.leaves x a :=
      List.mem_filterMap.mpr ⟨c,early_iff.mpr lt,by simp [entry,free]⟩
    exact (List.find?_eq_none.mp val _ mem (decide_eq_true key)).elim

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
