module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWalletRows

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

open Accounting (localBound edits_local edits_peak zero_clear edits_zero)

def editsAt (m q R : Nat → Nat) : Many.Test m q := fun z k i t ↦
  Cuts.edits (Varying.positive q z) k i t ≤ R z

def localAt (m q R : Nat → Nat) : Many.Test m q := fun z k i t ↦
  localBound k i t ≤ R z

def oneFee (m q : Nat → Nat) := editsAt m q (fun _ ↦ 0)

theorem edits_cost {R : Nat → Nat} (few : Sub u (editsAt m q R)) (fit : Past.fits q R) :
    Past.affordable u := by
  obtain ⟨N,late⟩ := few
  exact ⟨_,fit,N,fun _ _ hz pos cap _ _ run hit yes full ↦
    edits_peak ((Cuts.total_le run hit full).trans (Density.touched_bound run hit))
      (late hz pos cap run hit yes)⟩

theorem local_cost {R : Nat → Nat} (few : Sub u (localAt m q R)) (fit : Past.fits q R) :
    Past.affordable u := by
  obtain ⟨N,late⟩ := few
  exact edits_cost ⟨N,fun _ _ hz pos cap _ _ run hit yes ↦
    (edits_local run hit).trans (late hz pos cap run hit yes)⟩ fit

theorem one_clear (m q : Nat → Nat) : Past.clear (oneFee m q) :=
  ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ zero_clear run hit (Nat.eq_zero_of_le_zero yes)⟩

theorem one_cost (m q : Nat → Nat) : Past.affordable (oneFee m q) :=
  ⟨_,PolyBound.const 1,0,fun _ _ _ _ _ _ _ _ _ yes _ ↦
    (edits_zero.mp (Nat.eq_zero_of_le_zero yes)).le⟩

theorem controlled_edits (pq : PolyBound q)
    (few : ∀ R, Growing R → UniformSmall (error W (outside (editsAt m q R)))) :
    Controlled W q := by
  have nested : Nested (fun d ↦ outside (editsAt m q (fun _ ↦ d))) :=
    fun _ _ _ _ _ le _ _ yes ↦ yes.imp_right (fun low ↦ Nat.le_trans low le)
  intro a
  obtain ⟨d,small⟩ := (thresholds _ nested W).mpr few a
  exact ⟨_,edits_cost ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes⟩ (Past.fits_const pq d),small⟩

theorem controlled_local (pq : PolyBound q)
    (few : ∀ R, Growing R → UniformSmall (error W (outside (localAt m q R)))) :
    Controlled W q := by
  have nested : Nested (fun d ↦ outside (localAt m q (fun _ ↦ d))) :=
    fun _ _ _ _ _ le _ _ yes ↦ yes.imp_right (fun low ↦ Nat.le_trans low le)
  intro a
  obtain ⟨d,small⟩ := (thresholds _ nested W).mpr few a
  exact ⟨_,local_cost ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes⟩ (Past.fits_const pq d),small⟩

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
