module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

def Matching (p : Instant.Rule (User m)) : Prop :=
  (∀ x e f, 0 < e → 0 < f → p x e = true → p x f = true → e = f) ∧
    ∀ x y e, 0 < e → p x e = true → p y e = true → x = y

def select (a : Reserve.Plan m q) : Table m q :=
  fun x j ↦ decide ((a x).val = j.val+1 ∧ ∀ y, (a y).val = j.val+1 → y = x)

theorem select_row {a : Reserve.Plan m q} {e : Nat} (pos : 0 < e)
    (on : rows (select a) i x e = true) :
    (a x).val = e ∧ ∀ y, (a y).val = e → y = x := by
  have le := of_decide_eq_true (Bool.and_eq_true_iff.mp on).1
  obtain ⟨eq,lt⟩ := FilterBook.slot (i := i) pos le
  rw [← eq,rows_at _ _ lt] at on
  rw [← eq]
  exact of_decide_eq_true on

theorem select_matching (i : Slot q) (a : Reserve.Plan m q) : Matching (rows (select a) i) := by
  constructor
  · intro x e f pe pf he hf
    exact (select_row pe he).1.symm.trans (select_row pf hf).1
  intro x y e pe he hf
  exact (select_row pe he).2 y (select_row pe hf).1 |>.symm

theorem select_matches (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    Matches (select (Reserve.plan i t)) k i t := by
  constructor
  · intro x j eq
    refine decide_eq_true ⟨eq,fun y hy ↦ ?_⟩
    change tip t.dag t.log (i.val+1) x = j.val+1 at eq
    change tip t.dag t.log (i.val+1) y = j.val+1 at hy
    have hx := (Reserve.tip_mem (show 0 < tip t.dag t.log (i.val+1) x by omega)).2
    have hy' := (Reserve.tip_mem (show 0 < tip t.dag t.log (i.val+1) y by omega)).2
    rw [eq] at hx
    rw [hy] at hy'
    exact log.unique _ (Nat.zero_lt_succ _) _ _ hy' hx
  intro x j debt
  exact decide_eq_false fun both ↦ due_not_last log hit debt both.1

theorem empty_matching : Matching (m := m) (fun _ _ ↦ false) := by
  simp only [Matching,Bool.false_eq_true,false_implies,implies_true,and_self]

theorem code_matching {B : Fin R → Table m q} (i : Slot q) (a : Fin (R+1))
    (good : ∀ j, Matching (rows (B j) i)) : Matching (code B i a) := by
  unfold code
  cases finSuccEquiv R a with
  | none => exact empty_matching
  | some j => exact good j

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
