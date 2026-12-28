module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawForce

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

variable (C : ByTables p) (W : Law m) (d : Target.Selectors m q) (pm : PolyBound m)
    (pq : PolyBound q) (b : Nat)

def residual (C : ByTables p) (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q)
    (b : Nat) : PublicEvent m := fun z k t ↦
  Limit.stage W d pq b z k t ∧ (C d b).choose.distant (fun _ ↦ b) d z k t

include pm in
theorem implemented : Remainder d (residual C W d pq b) :=
  (Limit.implement W d pm pq b).and ((C d b).choose.constant pm pq b d)

theorem thin (cap : k ≤ q z+2) : Thin W d b z k (residual C W d pq b z k) := by
  intro B
  refine le_trans ?_ (Limit.stage_thin W d pq b cap B)
  exact mul_le_mul_right ((W z k).mono fun _ h ↦ ⟨h.1.1,h.2⟩) _

theorem forced {t : Transcript (User (m z))} (cap : k ≤ q z+2)
    (run : RealLog (q z) (Varying.positive q z) k t) (ok : residual C W d pq b z k t) :
    far d b z k t ∧ p d b z k t := by
  refine ⟨ok.1.2,?_⟩
  by_contra no
  obtain ⟨j,le⟩ := (C d b).choose_spec z k t ⟨cap,run,ok.1.2⟩ no
  exact (ok.2.2 j).not_ge le

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
