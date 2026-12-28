module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreNames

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

def width (m q R : Nat) := Fintype.card (Note m q R)

theorem width_eq : width m q R = ((m+1)*(q+2))^R := by
  simp only [width,Note,User,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]

theorem width_poly {a v : Nat → Nat} (pa : PolyBound a) (pv : PolyBound v) (R : Nat) :
    PolyBound (fun z ↦ width (a z) (v z) R) := by
  simp only [width_eq]
  exact Phase.Learning.BatchFit.Many.Meter.pow_poly
    ((pa.add (PolyBound.const 1)).mul (pv.add (PolyBound.const 2))) R

noncomputable def notes (m q R : Nat) (j : Fin (width m q R)) : Table m q :=
  policy ((Fintype.equivFin (Note m q R)).symm j)

theorem served (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t) :
    (∃ j, Matches (notes m q R j) k i t) ↔ (payers k i t).card ≤ R := by
  rw [← pack_iff log hit]
  constructor
  · exact fun ⟨j,yes⟩ ↦ ⟨_,yes⟩
  rintro ⟨w,yes⟩
  refine ⟨(Fintype.equivFin _) w,?_⟩
  unfold notes
  rwa [Equiv.symm_apply_apply]

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
