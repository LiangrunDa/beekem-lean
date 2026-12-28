module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditReader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace EditMenu

open Levels.RunBook.Repair
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def width (m q R : Nat) := Fintype.card (Script m q R)

theorem width_eq (m q R : Nat) :
    width m q R = ((m+1)*(2*((q+2)*((q+2)*(q+2))))+1)^R := by
  simp only [width,Script,RunBook.Atom,User,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin]

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :
    PolyBound (fun z ↦ width (m z) (q z) R) := by
  simp only [width_eq]
  let p := pq.add (PolyBound.const 2)
  let u := (pm.add (PolyBound.const 1)).mul ((PolyBound.const 2).mul (p.mul (p.mul p)))
  exact pow_poly (u.add (PolyBound.const 1)) R

noncomputable def codes (m q R : Nat) : Fin (width m q R) ≃ Script m q R :=
  (Fintype.equivFin (Script m q R)).symm

noncomputable def lift (pm : PolyBound m) (pq : PolyBound q)
    (B : Family.Policies.Rules m q) (R : Nat) : Family.Policies.Rules m q where
  size z := B.size z * width (m z) (q z) R
  poly := B.poly.mul (width_poly pm pq R)
  entry z k x :=
    let w : Fin (B.size z) × Fin (width (m z) (q z) R) := finProdFinEquiv.symm x
    RunBook.Repair.replace (codes (m z) (q z) R w.2) (B.entry z k w.1)
  read z k x :=
    let w : Fin (B.size z) × Fin (width (m z) (q z) R) := finProdFinEquiv.symm x
    patch (codes (m z) (q z) R w.2) (B.read z k w.1)
  fee := by
    obtain ⟨p,pp,fast⟩ := B.fee
    refine ⟨_,RunBook.Repair.fee_poly pm pq (Chart.fee_poly pm pq) pp,?_⟩
    intro z k pos _
    exact patch_steps _ (fast z k pos _)

variable (pm : PolyBound m) (pq : PolyBound q) (B : Family.Policies.Rules m q)
    (R : Nat) (d : Target.Selectors m q) {z k : Nat} {t : Transcript (User (m z))}

theorem covers_iff (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    (lift pm pq B R).covers d z k t ↔ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
      ∃ a, expense (B.entry z k a) (Varying.positive q z) k (d z).2.2.1 t ≤ R := by
  unfold Family.Policies.Rules.covers
  simp only [lift]
  rw [← finProdFinEquiv.exists_congr_right,Prod.exists,← exists_and_left]
  apply exists_congr
  intro a
  simp only [Equiv.symm_apply_apply]
  rw [← exact_expense R (B.entry z k a) run hit]
  constructor
  · exact fun ⟨a,yes⟩ ↦ ⟨_,yes⟩
  rintro ⟨C,yes⟩
  obtain ⟨j,rfl⟩ := (codes (m z) (q z) R).surjective C
  exact ⟨j,yes⟩

end EditMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
