module

public import Proofs.BeeKEM.Security.SelectLevelsSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Criterion

open Evidence

variable {C : Criterion m q h} {M N : Profile m q} {i j : Slot q} {d : Nat}

theorem accepts_height (fit : C.Fits M) (le : d ≤ M.keep j) :
    C.accepts (fun E ↦ E.Allows j M d) :=
  C.mono (fun _ ok ↦ ok.mono le (n := j.val) ⟨fun _ ↦ id,fun _ _ ↦ min_le_left _ _⟩ le_rfl)
    (fit.2 j)

theorem raise (fit : C.Fits M) (j : Slot q) : C.Fits (C.put j M) := by
  have strong : Stronger h (q+1) (C.put j M) M := by
    refine ⟨fun _ ↦ id,fun a _ ↦ ?_⟩
    by_cases eq : a = j
    · subst a
      simp only [put,Function.update_self]
      exact C.le_height (min_le_right _ _) (accepts_height fit (min_le_left _ _))
    simp only [put,Function.update_of_ne eq]
    exact min_le_left _ _
  refine ⟨fit.1,fun a ↦ ?_⟩
  by_cases eq : a = j
  · subst a
    rw [show (C.put j M).keep j = C.height j M from Function.update_self ..]
    exact C.mono (fun _ ok ↦ ok.mono le_rfl strong j.isLt.le) (C.height_spec j M).2
  rw [show (C.put j M).keep a = M.keep a from Function.update_of_ne eq _ _]
  exact C.mono (fun _ ok ↦ ok.mono le_rfl strong a.isLt.le) (fit.2 a)

theorem greedy_le (C : Criterion m q h) (j : Slot q) : C.greedy.keep j ≤ h :=
  ((C.invariant le_rfl).fits j j.isLt).1

theorem greedy_iff (C : Criterion m q h) (le : d ≤ h) :
    d ≤ C.greedy.keep j ↔ C.accepts (fun E ↦ E.Allows j C.greedy d) := by
  refine ⟨accepts_height C.greedy_fits,fun ok ↦ ?_⟩
  have high := C.le_greedy (raise C.greedy_fits j) j
  rw [show (C.put j C.greedy).keep j = C.height j C.greedy from Function.update_self ..,
    min_eq_left (C.height_spec j _).1] at high
  exact (C.le_height le ok).trans high

def openAt (h : Nat) (i : Slot q) (M : Profile m q) : Item m i → Prop
  | .inl x => M.initial x = false
  | .inr a => M.keep (Fin.castLE i.isLt a) < h

def extendAt (i : Slot q) (M : Profile m q) : Item m i → Evidence m q h → Prop
  | .inl x => fun E ↦ E.initial x = true
  | .inr a => fun E ↦ E.Allows (Fin.castLE i.isLt a) M (M.keep (Fin.castLE i.isLt a)+1)

def Closed (C : Criterion m q h) (i : Slot q) (M : Profile m q) : Prop :=
  ∀ c, openAt h i M c → ¬ C.accepts (extendAt i M c)

theorem greedy_closed (C : Criterion m q h) (i : Slot q) : C.Closed i C.greedy := by
  rintro (x|a) off yes
  · have eq : C.greedy.initial = C.start := (C.invariant le_rfl).init
    change C.greedy.initial x = false at off
    rw [eq,(C.start_iff x).mpr yes] at off
    contradiction
  let j := Fin.castLE i.isLt a
  exact Nat.not_succ_le_self (C.greedy.keep j) ((C.greedy_iff (j := j)
    (show C.greedy.keep j + 1 ≤ h from off)).mpr yes)

theorem Closed.bounds (stop : C.Closed i M) (fit : C.Fits N) :
    Stronger h (i.val+1) M N := by
  have leaf : ∀ x, N.initial x = true → M.initial x = true := by
    intro x mark
    exact Bool.eq_true_of_not_eq_false fun no ↦ stop (.inl x) no (fit.1 x mark)
  refine ⟨leaf,?_⟩
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro before
    apply le_of_not_gt
    intro high
    obtain ⟨room,below⟩ := lt_min_iff.mp high
    have prev : Stronger h j.val M N :=
      ⟨leaf,fun a lt ↦ ih a (show a < j from lt) (lt.trans before)⟩
    apply stop (.inr ⟨j.val,before⟩) below
    exact C.mono (fun _ ok ↦ ok.mono (Nat.succ_le_of_lt room) prev le_rfl) (fit.2 j)

theorem short_iff (C : Criterion m q h) (i : Slot q) :
    C.greedy.keep i < h ↔ ∃ M : Profile m q, M.keep i < h ∧ C.Closed i M := by
  refine ⟨fun low ↦ ⟨_,low,C.greedy_closed i⟩,?_⟩
  rintro ⟨M,low,stop⟩
  have cap := (stop.bounds C.greedy_fits).2 i (Nat.lt_succ_self _)
  rw [min_eq_left (C.greedy_le i)] at cap
  exact cap.trans_lt low

end Criterion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
