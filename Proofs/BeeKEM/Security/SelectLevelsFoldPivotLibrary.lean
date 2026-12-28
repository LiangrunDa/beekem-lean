module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotExtra

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

namespace Personal

open Storage.Personal (Expensive)
open Storage (stock)

theorem width_poly {N : Nat → Nat} (pm : PolyBound m) (pn : PolyBound N) :
    PolyBound (fun z ↦ Storage.Personal.width (m z) (N z)) := by
  simp only [Storage.Personal.width_eq]
  have p := pm.add (PolyBound.const 2)
  exact (pn.mul pn).mul (p.mul p)

noncomputable def trials (D : Library m q) (pm : PolyBound m) : Limit.Trials m q where
  seeds z _ := Storage.Personal.Seed (m z) (q z)
  finite _ _ := inferInstance
  live _ _ := inferInstance
  width z := Storage.Personal.width (m z) (D.size z)
  poly := width_poly pm D.poly
  table z _ := Storage.Personal.trial (D.entry z)

def expensive (D : Library m q) (L : Nat → Nat) : Demands m q :=
  fun d b z k t ↦ Expensive (D.entry z) b (L z) k (d z).2.2.1 t

theorem by_trials (pm : PolyBound m) (D : Library m q) (pL : PolyBound L) :
    ByTrials (expensive D L) := by
  intro d b
  refine ⟨trials D pm,L,pL,fun z k t run no ↦ ?_⟩
  rw [expensive,Expensive] at no
  push Not at no
  obtain ⟨a,c,s,H,few,apart,cheap⟩ := no
  apply ((trials D pm).dense_iff d _ _ _ _ t).mpr
  exact Storage.Personal.frequent run.2.1.log.toActual run.2.2.1 apart few cheap

theorem by_tables (pm : PolyBound m) (pq : PolyBound q) (D : Library m q) (pL : PolyBound L) :
    ByTables (expensive D L) :=
  (iff_trials pm pq).mpr (by_trials pm D pL)

end Personal

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
