module

public import Proofs.BeeKEM.PPT.Frontier.PilotEligible
public import Proofs.BeeKEM.PPT.Frontier.PilotEstimate
public import Proofs.BeeKEM.PPT.Frontier.PilotProgram
public import Proofs.BeeKEM.PPT.Frontier.PilotSupport
public import Proofs.BeeKEM.PPT.Frontier.PilotValue

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

open Classical

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem reward_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T)
    (time : ComputableInPolyTime N encUnary encUnary) :
    UniformSmall (magnitude (cut q (reward S T N))) := by
  obtain ⟨u⟩ := runs b client
  let p' := inputs p time
  let Y := survey S T N
  let G := chosenPlan m q (bundle S m q r N)
  have sound : Moving.Sound G := Moving.gated_sound _ _
  let w := Notice.wider p' ((Notice.defaultFast p' (width_time p')).prints p')
  let v : Moving.Printed G := Moving.gated_print w (gate_time p') (printer p')
  have build := Porch.built (boxes b time) (efficient p time u) v (safe S T N)
    (actor_client p time client).control
  apply (compare p hk T N).transfer
  exact Intake.earned_small p' (Y := Porch.projected S Y) (U := fun _ ↦ actor S N T)
    (bounded v.count) sound (Intake.all_small p' hk se
      (Varying.poly_height (bounded p.size.queries))
      (Intake.shares sound) (Intake.seals sound) build.1 (fun _ ↦ build.2))

theorem earned_small (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T)
    (time : ComputableInPolyTime N encUnary encUnary) :
    UniformSmall (magnitude (cut q (earned S T N))) :=
  Family.scale_small (factor_poly time) (reward_small b hk se client time)
    (fun z k _ ↦ value S T N z (clipped q z k))

theorem close (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (client : FlexClient (channel S W m) W T) (ok : Packed S T) :
    Residual.Close (totalFlex pos S T) (After.missed S T (full m q r)) :=
  full_close p hk (converge (bounded p.size.queries) ok
    (fun e ↦ earned_small b hk se client (FairRows.base_time e)))

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
