module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBiasSplit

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

def Controlled (W : Law m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ u : Many.Test m q, Past.affordable u ∧ Accuracy a (error W (outside u))

theorem controlled_price (real : Actual W q) :
    Controlled W q ↔ ∀ a : Nat, ∃ d, Accuracy a (error W (outside (power m q d))) := by
  constructor
  · intro good a
    obtain ⟨u,⟨L,⟨d,N,le⟩,M,cost⟩,few⟩ := good a
    refine ⟨d,real.weaken ⟨max N M,?_⟩ few⟩
    intro z k late pos cap i t run hit yes
    by_cases bad : conflict m q z k t
    · exact .inl bad
    have free := fits_here run hit bad
    obtain ⟨n,m⟩ := max_le_iff.mp late
    exact .inr ⟨free,(cost m pos cap run hit (yes.resolve_left bad) free).trans (le z n)⟩
  intro good a
  obtain ⟨d,few⟩ := good a
  exact ⟨_,paid_fee m q (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩,few⟩

theorem controlled_iff (real : Actual W q) :
    Controlled W q ↔ ∀ R, Growing R →
      UniformSmall (mass q W (excess m q (fun z ↦ z^(R z)))) := by
  have nested : Nested (fun d ↦ outside (power m q d)) :=
    fun _ _ _ _ pos le _ _ yes ↦ yes.imp_right (fun low ↦ powers m q pos le low)
  rw [controlled_price real,thresholds _ nested W]
  apply forall_congr'
  intro R
  apply forall_congr'
  intro _
  exact ⟨fun low ↦ low.mono fun _ _ pos ↦ (mass_eq real _ pos).le,
    fun low ↦ low.mono fun _ _ pos ↦ (mass_eq real _ pos).ge⟩

theorem controlled_adds (pq : PolyBound q)
    (few : ∀ R, Growing R → UniformSmall (error W (outside (within m q R)))) :
    Controlled W q := by
  have nested : Nested (fun d ↦ outside (within m q (fun _ ↦ d))) :=
    fun _ _ _ _ _ le _ _ yes ↦ yes.imp_right (fun low ↦ low.trans le)
  intro a
  obtain ⟨d,small⟩ := (thresholds _ nested W).mpr few a
  have bound : Past.invitations (within m q (fun _ ↦ d)) d :=
    ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes⟩
  exact ⟨_,bound.cost pq,small⟩

theorem controlled_approx (real : Actual W q) (good : Approx W q) : Controlled W q := by
  intro a
  obtain ⟨u,_,low,few⟩ := good a
  exact ⟨u,low,real.weaken ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ .inr yes⟩ few⟩

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
