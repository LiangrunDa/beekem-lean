module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunExposed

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

namespace RunMenu

open Levels.RunBook
open Varying (height poly_height)
open Registration
open Levels.Online.Adaptive.Ordinal (Chart)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def width (m q R : Nat) := Fintype.card (Word m q R)

theorem width_eq (m q R : Nat) :
    width m q R = ((m+1)*(2*((q+2)*((q+2)*(q+2)))))^R := by
  simp only [width,Word,Atom,User,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (R : Nat) :
    PolyBound (fun z ↦ width (m z) (q z) R) := by
  simp only [width_eq]
  let p := pq.add (PolyBound.const 2)
  exact pow_poly ((pm.add (PolyBound.const 1)).mul ((PolyBound.const 2).mul
    (p.mul (p.mul p)))) R

noncomputable def tables (m q R : Nat) : Fin (width m q R) ≃ Word m q R :=
  (Fintype.equivFin (Word m q R)).symm

noncomputable def rules (pm : PolyBound m) (pq : PolyBound q) (R : Nat) : Family.Policies.Rules m q where
  size z := width (m z) (q z) R
  poly := width_poly pm pq R
  entry z _ a := (chart (q z) (denies (tables (m z) (q z) R a))).policy
  read z _ a := (chart (q z) (denies (tables (m z) (q z) R a))).reader
  fee := ⟨_,Chart.fee_poly pm pq,fun z _ _ a ↦
    (chart (q z) (denies (tables (m z) (q z) R a))).steps⟩

variable (pm : PolyBound m) (pq : PolyBound q) (R : Nat) (d : Target.Selectors m q)
    {z k : Nat} {t : Transcript (User (m z))}

theorem covers_iff (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    (rules pm pq R).covers d z k t ↔ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
      price (Varying.positive q z) k (d z).2.2.1 t ≤ R := by
  rw [← exact_price R run hit]
  constructor
  · exact fun ⟨a,yes⟩ ↦ ⟨tables (m z) (q z) R a,yes⟩
  rintro ⟨C,yes⟩
  obtain ⟨a,rfl⟩ := (tables (m z) (q z) R).surjective C
  exact ⟨a,yes⟩

theorem local_iff (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) (pos : 1 ≤ k)
    (vis : TracePlan.LocalPeers (d z).2.2.1 t) :
    (rules pm pq R).covers d z k t ↔ TracePlan.InitialClear k (d z).2.2.1 t ∧
      (LeafChoice.exposed t).card ≤ R := by
  rw [covers_iff pm pq R d run hit,price_exposed run hit pos vis,Cuts.Full,run.local_full hit vis]

end RunMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
