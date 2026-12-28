module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFundsAlong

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

open Accounting (thin snapshots adds)

def alone (m q : Nat → Nat) : Many.Test m q := fun _ _ i t ↦ adds i t = 0

def localSafe (m q : Nat → Nat) : Many.Test m q := fun _ _ i t ↦
  thin i t (t.dag.atEvent (i.val+1)) ∧ snapshots i t ∧ ¬ TracePlan.Unseen i t

theorem alone_few (m q : Nat → Nat) : Past.invitations (alone m q) 0 :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ has ↦ Nat.le_of_eq has⟩

theorem local_few (m q : Nat → Nat) : Past.invitations (localSafe m q) 3 :=
  Past.localViews.few ⟨0,fun _ _ _ _ _ _ _ _ _ has ↦ has.1⟩

theorem local_clear (m q : Nat → Nat) : Past.clear (localSafe m q) :=
  ⟨0,fun _ _ _ pos _ _ _ run hit has ↦
    (Accounting.local_full run hit pos has.1 has.2.1).mpr has.2.2⟩

theorem either_clear (x : Past.clear u) (y : Past.clear v) :
    Past.clear (fun z k i t ↦ u z k i t ∨ v z k i t) := by
  obtain ⟨N,a⟩ := x
  obtain ⟨M,b⟩ := y
  refine ⟨max N M,?_⟩
  intro z k late pos cap i t run hit has
  exact has.elim (a ((le_max_left _ _).trans late) pos cap run hit)
    (b ((le_max_right _ _).trans late) pos cap run hit)

theorem either_fee (x : Past.affordable u) (y : Past.affordable v) :
    Past.affordable (fun z k i t ↦ u z k i t ∨ v z k i t) := by
  obtain ⟨L,pL,N,a⟩ := x
  obtain ⟨R,pR,M,b⟩ := y
  refine ⟨_,pL.add pR,max N M,?_⟩
  intro z k late pos cap i t run hit has full
  rcases has with left|right
  · exact (a ((le_max_left _ _).trans late) pos cap run hit left full).trans (Nat.le_add_right ..)
  exact (b ((le_max_right _ _).trans late) pos cap run hit right full).trans (Nat.le_add_left ..)

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
