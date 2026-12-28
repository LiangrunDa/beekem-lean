module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchFlags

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

namespace Matching

def Fixed (p : Flags m) := ∀ z, Storage.Matching (p z)

def count (m q : Nat → Nat) (z : Nat) := Fintype.card (Reserve.Plan (m z) (q z))

theorem count_eq : count m q = fun z ↦ (q z+2)^(m z+1) :=
  funext fun z ↦ Reserve.plans (m z) (q z)

theorem count_poly (b : Forecast.Bounded m) (pq : PolyBound q) : PolyBound (count m q) := by
  rw [count_eq]
  exact b.tables pq

noncomputable def directory (pc : PolyBound (count m q)) : Library m q where
  size := count m q
  poly := pc
  entry z j := Storage.select ((Fintype.equivFin (Reserve.Plan (m z) (q z))).symm j)

variable (pc : PolyBound (count m q)) (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)

theorem fixed (u : Pinned.Choice ((directory pc).groups pm pq)) :
    Fixed (fun z ↦ ((directory pc).split d pm pq).table z (u z)) := by
  intro z
  exact Storage.code_matching (B := (directory pc).entry z) (d z).2.2.1 (u z)
    (fun _ ↦ Storage.select_matching _ _)

theorem exact_cover {z k : Nat} {t : Transcript (User (m z))}
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k (d z).2.2.1.val t) :
    (directory pc).serves d z k t := by
  refine ⟨Fintype.equivFin _ (Reserve.plan (d z).2.2.1 t),?_⟩
  simp only [directory,Equiv.symm_apply_apply]
  exact Storage.select_matches log hit

theorem total : ActualEq ((directory pc).missed d) (fun _ _ _ ↦ False) := by
  intro _ _ _ log
  exact iff_false_intro fun bad ↦ bad.2 (exact_cover pc d log bad.1)

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
