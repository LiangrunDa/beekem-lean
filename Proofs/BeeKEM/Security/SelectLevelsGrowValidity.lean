module

public import Proofs.BeeKEM.Security.SelectLevelsEndFilterSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h}

def solo (q : Nat) (x : User m) : Profile m q :=
  ⟨fun y ↦ decide (x = y),fun _ ↦ 0⟩

def change (M : Profile m q) (i : Slot q) (d : Nat) : Profile m q :=
  {M with keep := Function.update M.keep i d}

theorem zero (E : Evidence m q h) (M : Profile m q) (i : Slot q) : E.Allows i M 0 :=
  ⟨fun pos ↦ (Nat.lt_irrefl 0 pos).elim,fun _ _ _ le ↦ (Nat.not_lt_zero _ le).elim⟩

theorem solo_iff (x : User m) : E.Valid (solo q x) ↔ E.initial x = true := by
  constructor
  · exact fun ok ↦ ok.1 x (decide_eq_true rfl)
  intro yes
  exact ⟨fun y on ↦ (of_decide_eq_true on : x = y) ▸ yes, fun j ↦ zero _ _ j⟩

theorem agrees (M : Profile m q) (i : Slot q) (d : Nat) (h : Nat) :
    Stronger h i.val (change M i d) M ∧ Stronger h i.val M (change M i d) := by
  constructor <;> refine ⟨fun _ ↦ id,fun j lt ↦ ?_⟩ <;>
    simp only [change,Function.update_of_ne (show j ≠ i from fun eq ↦ by subst j; omega)] <;> exact min_le_left _ _

theorem untouched (E : Evidence m q h) (n : Nat) (j : Slot q) (le : n ≤ j.val) :
    (E.fill n).keep j = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Evidence.fill,dite_eq_left (show n < q+1 from by omega)]
    have ne : j ≠ (⟨n,by omega⟩ : Slot q) := fun eq ↦ by
      have : j.val = n := congrArg Fin.val eq
      omega
    simp only [Evidence.put,Function.update_of_ne ne,ih (by omega)]

theorem valid_change (E : Evidence m q h) (i : Slot q) (d : Nat) :
    E.Valid (change (E.fill i.val) i d) ↔ E.Allows i (E.fill i.val) d := by
  have partialOk := E.fill_partial (n := i.val) i.isLt.le
  obtain ⟨left,right⟩ := agrees (E.fill i.val) i d h
  constructor
  · intro yes
    exact (yes.2 i).mono (by simp [change]) right le_rfl
  intro allow
  refine ⟨fun x on ↦ ?_,fun j ↦ ?_⟩
  · change (E.fill i.val).initial x = true at on
    rwa [partialOk.init] at on
  by_cases eq : j = i
  · subst j
    exact allow.mono (by simp [change]) left le_rfl
  rw [show (change (E.fill i.val) i d).keep j = (E.fill i.val).keep j from
    Function.update_of_ne eq ..]
  rcases lt_or_ge j.val i.val with lt|le
  · exact (partialOk.fits j lt).2.mono le_rfl left lt.le
  rw [untouched E _ _ le]
  exact zero _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow
