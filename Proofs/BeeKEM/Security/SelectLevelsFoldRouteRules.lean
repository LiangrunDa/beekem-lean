module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteReader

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

namespace RouteMenu

open Levels.Assignment
open Levels.RunBook.Repair (expense)
open Varying (height poly_height)
open Registration
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

abbrev Prior (B : Family.Policies.Rules m q) := ∀ z, Nat → Assignment.Pool (m z) (B.size z)

def independent (B : Family.Policies.Rules m q) (pos : ∀ z, 0 < B.size z) : Prior B :=
  fun z _ ↦ Assignment.Pool.uniform _ _ (pos z)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (B : Family.Policies.Rules m q) (D : Prior B) (R : Nat) (d : Target.Selectors m q)

noncomputable def assign (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (B : Family.Policies.Rules m q) (D : Prior B) (R : Nat) : Family.Policies.Rules m q where
  size z := Assignment.Pool.width (m z) (B.size z) R (L z)
  poly := Assignment.Pool.width_poly pm B.poly pl R
  entry z k a := Assignment.mix (B.entry z k) ((D z k).book R (L z) a)
  read z k a := Assignment.reader (B.read z k) ((D z k).book R (L z) a)
  fee := by
    obtain ⟨p,pp,fast⟩ := B.fee
    refine ⟨_,Assignment.fee_poly pm pq pp,?_⟩
    intro z k pos _
    exact Assignment.steps _ _ (fast z k pos)

noncomputable def rules := EditMenu.lift pm pq (assign pm pq pl B D R) R

def record (z k : Nat) (t : Transcript (User (m z))) :=
  Assignment.label (B.entry z k) R (Varying.positive q z) k (d z).2.2.1 t

def near (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  (D z k).Dense (L z+1) (record B R d z k t)

variable {z k : Nat} {t : Transcript (User (m z))}

theorem covers_iff (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t) :
    (rules pm pq pl B D R).covers d z k t ↔ Cuts.Full (Varying.positive q z) k (d z).2.2.1 t ∧
      ∃ a, Assignment.valid (record B R d z k t) ((D z k).book R (L z) a) := by
  rw [rules,EditMenu.covers_iff pm pq _ R d run hit]
  simp only [record,Assignment.valid_iff run,assign]

theorem covered (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t)
    (full : Cuts.Full (Varying.positive q z) k (d z).2.2.1 t)
    (dense : near B D R d L z k t) : (rules pm pq pl B D R).covers d z k t :=
  (covers_iff pm pq pl B D R d run hit).mpr ⟨full,(D z k).covers dense⟩

end RouteMenu

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
