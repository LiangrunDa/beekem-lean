module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixBlend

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

variable {s : Finset (User m)} {L : Nat}

noncomputable def pairs (B : Fin N → Table m q) (L : Nat)
    (a : Fin (N*N * FilterBook.count m L)) : Table m q :=
  let w := finProdFinEquiv.symm a
  let u := finProdFinEquiv.symm w.1
  blend (B u.1) (B u.2) L w.2

theorem pairs_iff {B : Fin N → Table m q} :
    (∀ j, R < (defects (pairs B L j) k i t).card) ↔
      ∀ a b j, R < (defects (blend (B a) (B b) L j) k i t).card := by
  constructor
  · intro all a b j
    simpa only [pairs,Equiv.symm_apply_apply] using
      all (finProdFinEquiv (finProdFinEquiv (a,b),j))
  intro all j
  exact all _ _ _

theorem pairs_far {B : Fin N → Table m q}
    (far : ∀ j, R < (defects (pairs B L j) k i t).card) (pos : 0 < L) (a : Fin N) :
    R < (defects (B a) k i t).card := by
  have same := pairs_iff.mp far a a ⟨0,FilterBook.count_pos m pos⟩
  have eq (M : Finset (User m)) : pick (B a) (B a) M = B a := by
    funext x
    simp only [pick,ite_self]
  simpa only [blend,eq] using same

theorem pairs_bound {B : Fin N → Table m q}
    (far : ∀ j, R < (defects (pairs B L j) k i t).card) (a b : Fin N)
    (few : s.card ≤ R) (common : defects (B a) k i t ∩ defects (B b) k i t ⊆ s) :
    L < Separator.fee (defects (B a) k i t \ s) (defects (B b) k i t \ s) :=
  blend_bound (pairs_iff.mp far a b) few common

noncomputable def stock (m q L : Nat) : Fin (FilterBook.count q L+2) → Table m q :=
  Fin.cases (fun _ _ ↦ true) (Fin.cases (fun _ _ ↦ false) (mask m q L))

theorem stock_top : stock m q L 0 = fun _ _ ↦ true := by simp only [stock,Fin.cases_zero]

theorem stock_bot : stock m q L (Fin.succ 0) = fun _ _ ↦ false := by
  simp only [stock,Fin.cases_succ,Fin.cases_zero]

theorem stock_mask (j : Fin (FilterBook.count q L)) : stock m q L j.succ.succ = mask m q L j := by
  simp only [stock,Fin.cases_succ]

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
