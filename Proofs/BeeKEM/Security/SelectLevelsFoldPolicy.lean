module

public import Proofs.BeeKEM.Security.SelectLevelsFoldJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

abbrev Rows (q : Nat) := Slot q → Bool

structure Policy (m q : Nat) where
  initial : User m → Bool
  rows : Transcript (User m) → Rows q
  past : ∀ j : Slot q, ∀ t r, Joint (j.val+1) t r → rows t j = rows r j

variable {a : Nat} {M N : Profile m q} {r : Transcript (User m)}
    {E D : Evidence m q h}

theorem height_le (e : Agree a E.optimal D.optimal) (le : i.val ≤ a)
    (row : E.row i = D.row i) (eq : E.inputs i = D.inputs i) :
    E.optimal.keep i ≤ D.optimal.keep i := by
  conv_rhs => rw [Evidence.optimal_eq]
  apply Evidence.le_limit _ (E.optimal_le i)
  have ok := (E.optimal_valid.2 i).mono le_rfl e.symm.stronger le
  exact ⟨row ▸ ok.1,fun l ps found ↦ ok.2 l ps (eq.symm ▸ found)⟩

theorem height_eq (init : E.initial = D.initial)
    (row : ∀ j : Slot q, j.val < a → E.row j = D.row j)
    (eq : ∀ j : Slot q, j.val < a → E.inputs j = D.inputs j) :
    Agree a E.optimal D.optimal := by
  induction a with
  | zero =>
    refine ⟨?_,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    exact (E.fill_partial le_rfl).init.trans (init.trans (D.fill_partial le_rfl).init.symm)
  | succ a ih =>
    have prev := ih (fun i lt ↦ row i (Nat.lt_succ_of_lt lt))
      (fun i lt ↦ eq i (Nat.lt_succ_of_lt lt))
    refine ⟨prev.init,?_⟩
    intro i lt
    have le := Nat.le_of_lt_succ lt
    exact le_antisymm (height_le prev le (row i lt) (eq i lt))
      (height_le prev.symm le (row i lt).symm (eq i lt).symm)

namespace Policy

variable (C : Policy m q) (hh : 0 < h)

def mask (w : Rows q) : Mask m q := ⟨C.initial,w⟩

def atLog (t : Transcript (User m)) : Mask m q := C.mask (C.rows t)

def best (t : Transcript (User m)) : Profile m q := (pick (C.atLog t) hh t).profile

theorem best_eq {t r : Transcript (User m)} (clean : ∀ j, 0 ∉ t.dag.past j)
    (same : ∀ j : Slot q, j.val < a → Joint (j.val+1) t r) :
    Agree a (C.best hh t) (C.best hh r) := by
  simp only [best,pick,profile_choose]
  exact height_eq rfl (fun j lt ↦ C.past j t r (same j lt))
    (fun i lt ↦ (same i lt).part.through clean i (Nat.lt_succ_self _))

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
