module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreLoss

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

abbrev Table (m q : Nat) := User m → Slot q → Bool

def want (t : Transcript (User m)) (k : Nat) (x : User m) (j : Slot q) :
    Query (User m) → Bool
  | .compromise b s => decide (x = b ∧ j.val+1 ∈ s ∧ (x,j.val+1) ∈ Scan.updates t.log ∧
      Scan.issuedAfter t.log s x (j.val+1) < k)
  | _ => false

def due (k : Nat) (i : Slot q) (t : Transcript (User m)) (x : User m) (j : Slot q) : Bool :=
  decide (j ≤ i) && t.log.any (want t k x j)

def last (i : Slot q) (t : Transcript (User m)) (x : User m) := tip t.dag t.log (i.val+1) x

theorem due_iff :
    due k i t x j = true ↔ j ≤ i ∧ ∃ s, Query.compromise x s ∈ t.log ∧ j.val+1 ∈ s ∧
      Query.update x (j.val+1) ∈ t.log ∧ Scan.issuedAfter t.log s x (j.val+1) < k := by
  rw [due,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,mem,ok⟩
    cases r <;> simp only [want,decide_eq_true_eq,Scan.mem_updates] at ok
    all_goals try contradiction
    obtain ⟨rfl,yes⟩ := ok
    exact ⟨_,mem,yes⟩
  rintro ⟨s,leak,seen,up,kept⟩
  exact ⟨_,leak,decide_eq_true ⟨rfl,seen,Scan.mem_updates.mpr up,kept⟩⟩

theorem due_not_last (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (yes : due k i t x j = true) : last i t x ≠ j.val+1 := by
  obtain ⟨_,s,leak,seen,up,kept⟩ := due_iff.mp yes
  exact fun eq ↦ Reserve.away log hit.1.1 hit.2.1 leak seen up kept eq.symm

def rows (B : Table m q) (i : Slot q) : Instant.Rule (User m) :=
  fun x e ↦ decide (e ≤ i.val+1) && B x (Target.slot q (e-1))

theorem rows_at (B : Table m q) (x : User m) (le : j ≤ i) :
    rows B i x (j.val+1) = B x j := by
  have slot : Target.slot q (j.val+1-1) = j :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  simp only [rows,decide_eq_true (Nat.succ_le_succ le),slot,Bool.true_and]

def Matches (B : Table m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  (∀ x j, last i t x = j.val+1 → B x j = true) ∧
    ∀ x j, due k i t x j = true → B x j = false

theorem matches_iff (B : Table m q) (log : Timing.Actual t.dag t.log) :
    Matches B k i t ↔ Fits (rows B i) k i t := by
  constructor
  · rintro ⟨keep,read⟩
    constructor
    · intro x e pos eq
      obtain ⟨same,le⟩ := FilterBook.slot (i := i) pos (eq.le.trans Reserve.tip_le)
      change rows B i x e = true
      rw [← same,rows_at _ _ le]
      exact keep x _ (eq.symm.trans same.symm)
    intro x s leak e seen up young skip
    change rows B i x e = true at skip
    have pre := of_decide_eq_true (Bool.and_eq_true_iff.mp skip).1
    obtain ⟨same,le⟩ := FilterBook.slot (i := i) (log.positive _ _ leak _ seen) pre
    rw [← same,rows_at _ _ le] at skip
    have bad := read x _ (due_iff.mpr ⟨le,s,leak,by rw [same]; exact ⟨seen,up,young⟩⟩)
    exact Bool.noConfusion (skip.symm.trans bad)
  rintro ⟨keep,read⟩
  constructor
  · intro x j eq
    have le := FilterBook.earlier (FilterBook.mem_bar.mpr ⟨x,eq⟩)
    rw [← rows_at B x le]
    exact keep _ _ (Nat.succ_pos _) eq.symm
  intro x j yes
  obtain ⟨le,s,leak,seen,up,kept⟩ := due_iff.mp yes
  rw [← rows_at B x le]
  exact Bool.eq_false_iff.mpr (read x s leak _ seen up kept)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
