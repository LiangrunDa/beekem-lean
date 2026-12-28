module

public import Proofs.BeeKEM.Security.CommonPackSearch
public import Proofs.BeeKEM.Security.CommonIntervalLayout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search

open Neighborhood (Coord value)
open Lottery.Retry (bits wire)

variable {X : Type} {P : Suite} {n m q h L B : Nat}

abbrev Init (X : Type) (P : Suite) (n m q h B : Nat) :=
  Slot q → Bool → Fin B → Input P n m q h → X → Bool

abbrev Step (X : Type) (P : Suite) (n m q h B : Nat) :=
  Slot q → Bool → Fin B → Input P n m q h → (X → Bool) → X → Bool

def grouped (E : Fin L ≃ (X → Bool)) (start : Init X P n m q h B)
    (next : Step X P n m q h B) (steps : Nat) : Search X P n m q h (B*L) B where
  group _ _ r := (finProdFinEquiv.symm r : Fin B × Fin L).1
  code r := E (finProdFinEquiv.symm r : Fin B × Fin L).2
  gather _ _ i a := some (finProdFinEquiv (i,E.symm a))
  start := start
  next := next
  steps := steps

theorem grouped_correct (E : Fin L ≃ (X → Bool)) (start : Init X P n m q h B)
    (next : Step X P n m q h B) (steps : Nat) : (grouped E start next steps).Correct := by
  intro j b r
  simp only [grouped, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem grouped_complete (E : Fin L ≃ (X → Bool)) (start : Init X P n m q h B)
    (next : Step X P n m q h B) (steps : Nat) (F : Test P n m q h (B*L))
    (order : Order X P n m q h B)
    (ok : (grouped E start next steps).Progress F order) :
    Complete (grouped E start next steps).decoder F :=
  complete _ F order (grouped_correct E start next steps) ok

def rowBits (q : Nat) : Fin (2^(q+1)) ≃ (Slot q → Bool) := bits _

def coordBits (m q : Nat) : Fin (2^(m+1+(q+1))) ≃ (Coord m q → Bool) :=
  (bits _).trans (Equiv.arrowCongr (wire m q).symm (Equiv.refl Bool))

def rows (start : Init (Slot q) P n m q h B) (next : Step (Slot q) P n m q h B)
    (steps : Nat) : Search (Slot q) P n m q h (B*2^(q+1)) B :=
  grouped (rowBits q) start next steps

def coords (start : Init (Coord m q) P n m q h B) (next : Step (Coord m q) P n m q h B)
    (steps : Nat) : Search (Coord m q) P n m q h (B*2^(m+1+(q+1))) B :=
  grouped (coordBits m q) start next steps

theorem rows_correct (start : Init (Slot q) P n m q h B) (next : Step (Slot q) P n m q h B)
    (steps : Nat) : (rows start next steps).Correct :=
  grouped_correct (rowBits q) start next steps

theorem coords_correct (start : Init (Coord m q) P n m q h B)
    (next : Step (Coord m q) P n m q h B) (steps : Nat) :
    (coords start next steps).Correct := grouped_correct (coordBits m q) start next steps

theorem row_code (start : Init (Slot q) P n m q h B) (next : Step (Slot q) P n m q h B)
    (steps : Nat) (T : Template m q B (q+1))
    (key : ∀ i a, (T.build i a).row = a) (r : Fin (B*2^(q+1))) :
    (rows start next steps).code r = (T.menu.mask r).row :=
  (key _ _).symm

theorem coord_code (start : Init (Coord m q) P n m q h 1)
    (next : Step (Coord m q) P n m q h 1) (steps : Nat)
    (r : Fin (1*2^(m+1+(q+1)))) :
    (coords start next steps).code r = value ((Template.unrestricted m q).menu.mask r) := by
  funext c
  cases c <;> rfl

theorem build_row (T : Template m q B (q+1)) (start : Init (Slot q) P n m q h B)
    (next : Step (Slot q) P n m q h B) (steps : Nat) (j : Slot q) (b : Bool)
    (r : Fin (B*2^(q+1))) :
    let R := rows start next steps
    T.menu.mask r = T.build (R.group j b r) (R.code r) := rfl

theorem build_coord (T : Template m q B (m+1+(q+1))) (start : Init (Coord m q) P n m q h B)
    (next : Step (Coord m q) P n m q h B) (steps : Nat) (j : Slot q) (b : Bool)
    (r : Fin (B*2^(m+1+(q+1)))) :
    let R := coords start next steps
    T.menu.mask r = T.build (R.group j b r) ((R.code r) ∘ (wire m q).symm) := by
  refine congrArg (T.build (finProdFinEquiv.symm r).1) ?_
  funext i
  simp [coords, grouped, coordBits, Equiv.arrowCongr]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search
