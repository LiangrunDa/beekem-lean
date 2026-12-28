module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFundsLocal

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

open Accounting (adds)

def options (m q R : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  alone m q z k i t ∨ localSafe m q z k i t ∨
    (Cuts.Full (Varying.positive q z) k i t ∧ adds i t ≤ d) ∨
    (Cuts.Full (Varying.positive q z) k i t ∧ (t.dag.past (i.val+1)).card ≤ R z)

theorem options_clear (m q R : Nat → Nat) (d : Nat) : Past.clear (options m q R d) := by
  unfold options
  exact either_clear (alone_few m q).none
    (either_clear (local_clear m q) (either_clear
      ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩
      ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩))

theorem options_fee (m : Nat → Nat) (pq : PolyBound q) {R : Nat → Nat}
    (fit : Past.fits q R) (d : Nat) : Past.affordable (options m q R d) := by
  unfold options
  refine either_fee ((alone_few m q).cost pq)
    (either_fee ((local_few m q).cost pq) (either_fee ?_ ?_))
  · exact Past.invitations.cost (d := d) ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.2⟩ pq
  exact Past.bounded.cost ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.2⟩ fit

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
