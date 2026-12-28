module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinExact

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Past

open Transfer (meet)
open Transfer.Output (Sub never)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

variable {u v : Many.Test m q} {R : Nat → Nat}

open Accounting (thin blind snapshots visibleExtra)
open Static.Small (partner)

def localViews (u : Many.Test m q) :=
  Sub u (fun _ _ i t ↦ thin i t (t.dag.atEvent (i.val+1)))

def covered (u : Many.Test m q) := Sub u (fun _ _ i t ↦ snapshots i t)

def seenUpdates (u : Many.Test m q) := Sub u (fun _ _ i t ↦ ¬ TracePlan.Unseen i t)

def report (q : Nat → Nat) (b : ∀ z, User (m z)) : Many.Test m q :=
  fun z k i t ↦ blind (b z) i t ∨ visibleExtra k i t (b z)

def dark (q : Nat → Nat) (b : ∀ z, User (m z)) : Many.Test m q :=
  fun z _ i t ↦ blind (b z) i t

theorem localViews.few (size : localViews u) : invitations u 3 := by
  obtain ⟨N,late⟩ := size
  exact ⟨N,fun _ _ hz pos cap _ _ run hit yes ↦
    Accounting.thin_adds run hit.2.2 (late hz pos cap run hit yes)⟩

theorem localViews.reported (size : localViews u) (j : Conflict.Choice m q) :
    Sub (meet u (Conflict.first j)) (meet u (report q (partner j))) := by
  obtain ⟨N,late⟩ := size
  refine ⟨N,fun z k hz pos cap i t run hit yes ↦ ⟨yes.1,?_⟩⟩
  have localSize := late hz pos cap run hit yes.1
  obtain ⟨b,eq,bad⟩ := (Accounting.local_iff run hit pos localSize _).mp yes.2.2.1
  have who : partner j z = b := by rw [partner,eq]; rfl
  rw [report,who]
  exact bad

theorem covered.dark (valid : covered u) (b : ∀ z, User (m z)) :
    Sub (meet u (report q b)) (meet u (dark q b)) := by
  obtain ⟨N,late⟩ := valid
  exact ⟨N,fun _ _ hz pos cap _ _ run hit yes ↦
    ⟨yes.1,yes.2.resolve_right (late hz pos cap run hit yes.1).excludes⟩⟩

theorem visible (good : seenUpdates u) (b : ∀ z, User (m z)) :
    Sub (meet u (dark q b)) (never m q) := by
  obtain ⟨N,late⟩ := good
  refine ⟨N,fun z _ hz pos cap _ _ run hit yes ↦ ?_⟩
  obtain ⟨on,s,leak,none⟩ := yes.2
  exact late hz pos cap run hit yes.1 ⟨b z,s,leak,on,none⟩

end Past

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
