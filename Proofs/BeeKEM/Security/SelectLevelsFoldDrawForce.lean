module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawListed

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

def Required (d : Target.Selectors m q) (b z k : Nat) (t : Transcript (User (m z))) :=
  k ≤ q z+2 ∧ RealLog (q z) (Varying.positive q z) k t ∧ far d b z k t

def ByTables (p : Demands m q) :=
  ∀ d b, ∃ B : Library m q, ∀ z k t, Required d b z k t → ¬ p d b z k t →
    ∃ j, Near d b z k (B.entry z j) t

def ByTrials (p : Demands m q) :=
  ∀ d b, ∃ (D : Limit.Trials m q) (L : Nat → Nat), PolyBound L ∧
    ∀ z k t, Required d b z k t → ¬ p d b z k t → D.Frequent d (L z) b z k t

theorem iff_trials (pm : PolyBound m) (pq : PolyBound q) : ByTables p ↔ ByTrials p := by
  constructor
  · intro yes d b
    obtain ⟨B,ok⟩ := yes d b
    exact ⟨Limit.enumerated B,fun _ ↦ 1,PolyBound.const 1,fun z k t run no ↦
      (Limit.enumerated_iff B).mpr (ok z k t run no)⟩
  intro yes d b
  obtain ⟨D,_,pL,good⟩ := yes d b
  exact ⟨D.library pm pq pL,fun z k t run no ↦ D.covers pm pq pL run.1 (good z k t run no)⟩

theorem ByTables.and (left : ByTables p) (right : ByTables v) :
    ByTables (fun d b z k t ↦ p d b z k t ∧ v d b z k t) := by
  intro d b
  obtain ⟨A,x⟩ := left d b
  obtain ⟨B,y⟩ := right d b
  refine ⟨A.append B,fun z k t run no ↦ ?_⟩
  by_cases a : p d b z k t
  · obtain ⟨j,ok⟩ := y z k t run fun h ↦ no ⟨a,h⟩
    exact ⟨finSumFinEquiv (.inr j),by simpa only [Library.append,Equiv.symm_apply_apply,Sum.elim_inr] using ok⟩
  obtain ⟨j,ok⟩ := x z k t run a
  exact ⟨finSumFinEquiv (.inl j),by simpa only [Library.append,Equiv.symm_apply_apply,Sum.elim_inl] using ok⟩

theorem avoid (pm : PolyBound m) (pq : PolyBound q) (D : Limit.Trials m q) (pL : PolyBound L) :
    ByTables (fun d b z k t ↦ ¬ D.Frequent d (L z) b z k t) :=
  (iff_trials pm pq).mpr fun _ _ ↦ ⟨D,L,pL,fun _ _ _ _ no ↦ not_not.mp no⟩

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
