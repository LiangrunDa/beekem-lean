module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonZero

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (p : PublicEvent m)

theorem no_flip (ok : B.Adequate d p) :
    (B.encode pm pq).works d p (L := fun _ ↦ 1) (fun _ _ _ ↦ ∅) := by
  rintro z k t ⟨pos,le,run,yes,hit⟩
  obtain ⟨w,covered⟩ := ok z k pos le t run hit yes
  refine ⟨0,w,?_,Finset.disjoint_empty_left _⟩
  exact (Policy.unchanged (B.read z k w) covered).subset

theorem passes (ok : B.Adequate d p) :
    (B.encode pm pq).passes d p :=
  Codebook.finite_iff.mp ⟨_,PolyBound.const 1,_,B.no_flip pm pq d p ok⟩

end Rules

namespace Codebook

variable {G : Codebook m q N} {d : Target.Selectors m q} {p : PublicEvent m}
    {B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)

namespace Batches

variable (H : G.Batches d p B) (pb : PolyBound B)

noncomputable def rules := G.expand pm pq (G.bounded_poly pb) d H.tables

theorem adequate : (H.rules pm pq pb).Adequate d p :=
  (G.expand_iff pm pq (G.bounded_poly pb) d p H.tables).mpr H.works

end Batches

include pm pq

theorem passes.rules (ok : G.passes d p) :
    ∃ R : Rules m q, R.Adequate d p := by
  obtain ⟨_,pb,H⟩ := ok
  exact ⟨_,H.adequate pm pq pb⟩

theorem adequate_iff :
    (∃ R : Rules m q, R.Adequate d p) ↔
    ∃ F : Codebook m q (Predictor.alphabet m q), F.passes d p := by
  constructor
  · rintro ⟨R,ok⟩
    exact ⟨_,R.passes pm pq d p ok⟩
  rintro ⟨_,ok⟩
  exact ok.rules pm pq

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
