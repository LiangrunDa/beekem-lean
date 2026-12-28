module

public import Proofs.BeeKEM.Security.CommonAdaptiveOff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

inductive Field (m q : Nat)
  | registered (u : User m)
  | localKey (u : User m)
  | dummy (j : Slot q)
  | epoch (j : Slot q)
deriving DecidableEq

abbrev Epoch (P : Suite) (m q h : Nat) := (Fin h → Batch.Pair P) × Row P m q h

def Field.Answer (P : Suite) (h : Nat) : Field m q → Type
  | .registered _ => P.PK
  | .localKey _ => Batch.Pair P
  | .dummy _ => Fin h → P.PK
  | .epoch _ => Epoch P m q h

abbrev Inputs (P : Suite) (m q h : Nat) := ∀ a : Field m q, a.Answer P h

def Field.allowed (M : Mask m q) : Field m q → Bool
  | .registered u => M.initial u
  | .localKey u => !M.initial u
  | .dummy _ => true
  | .epoch j => !M.row j

def readEpoch (x : Draw P m q h) (j : Slot q) : Epoch P m q h :=
  (fun l ↦ x.1 (focus j l), x.2 j)

def tape (x : Draw P m q h) : Inputs P m q h
  | .registered u => table x (init u)
  | .localKey u => x.1 (init u)
  | .dummy j => fun l ↦ table x (spare j l)
  | .epoch j => readEpoch x j

def experiment (pool : Index m q h → P.PK) (side : Draw P m q h) : Inputs P m q h
  | .registered u => pool (code m q h (init u))
  | .localKey u => side.1 (init u)
  | .dummy j => fun l ↦ pool (code m q h (spare j l))
  | .epoch j => readEpoch side j

def Agree (M : Mask m q) (left right : Inputs P m q h) : Prop :=
  ∀ a, a.allowed M = true → left a = right a

theorem Agree.symm {M : Mask m q} {left right : Inputs P m q h} (same : Agree M left right) :
    Agree M right left := fun a ok ↦ (same a ok).symm

theorem coins (M : Mask m q) (x : Draw P m q h) :
    Agree M (tape x) (tape (recoinAll M.allow x)) := by
  intro a ok
  cases a with
  | registered => rfl
  | localKey => rfl
  | dummy => rfl
  | epoch j =>
    have off : M.row j = false := by simpa [Field.allowed] using ok
    exact Prod.ext rfl (off_row j M x off).symm

theorem no_change (M : Mask m q) (off : ¬ ∃ j, M.row j = true) (x : Draw P m q h) :
    recoinAll M.allow x = x := by
  refine Prod.ext rfl ?_
  exact funext fun j ↦ off_row j M x (Bool.eq_false_iff.mpr fun h ↦ off ⟨j,h⟩)

theorem reuse (M : Mask m q) (K : Keys P) (j : Slot q)
    (on : M.row j = true) (w : Sample P n m q h) :
    Agree M (experiment w.2 w.1.1.2.1.1) (tape (world M K j w)) := by
  intro a ok
  cases a with
  | registered u => exact (name_old M K j w (a := init u) trivial ok).symm
  | localKey u =>
    have off : M.initial u = false := by simpa [Field.allowed] using ok
    exact (assign_keep M j (w.1.1.2.1.1.1, (parts K w).2.1) (a := init u) off).symm
  | dummy i => exact funext fun l ↦ (name_old M K j w (a := spare i l) trivial rfl).symm
  | epoch i =>
    have off : M.row i = false := by simpa [Field.allowed] using ok
    have ne : i ≠ j := by rintro rfl; exact Bool.false_ne_true (off.symm.trans on)
    exact Prod.ext (funext fun l ↦ (assign_keep M j (w.1.1.2.1.1.1, (parts K w).2.1) (a := focus i l) off).symm)
      (row_else M K j w ne).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
