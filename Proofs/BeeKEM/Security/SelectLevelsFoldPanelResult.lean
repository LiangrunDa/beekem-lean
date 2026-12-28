module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelBound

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

namespace UniformTests

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_on_schedules (ready : FlexFast T) (pL : PolyBound L) :
    OnSchedules (Many.Trees.Signed.flexScore hh S T) q L :=
  fun _ _ okF ↦ flex_schedule pq pr ready (flex_paid pm pq room ok sec pL) okF

theorem flex_peak (ready : FlexFast T) {B : Nat → Nat} (pB : PolyBound B) (pL : PolyBound L) :
    UniformSmall (peak (Many.Trees.Signed.flexScore hh S T) q B L) :=
  uniform (flex_on_schedules pm pq room ok pr sec ready pL) pB

theorem flex_common (ready : FlexFast T) : Common (Many.Trees.Signed.flexScore hh S T) q :=
  common fun _ pL ↦ flex_on_schedules pm pq room ok pr sec ready pL

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_on_schedules (ready : RawFast q A) (pL : PolyBound L) :
    OnSchedules (Many.Trees.Signed.rawScore hh S A q) q L :=
  fun _ _ okF ↦ raw_schedule pq pr ready (raw_paid pm pq room ok sec out pL) okF

theorem raw_peak (ready : RawFast q A) {B : Nat → Nat} (pB : PolyBound B) (pL : PolyBound L) :
    UniformSmall (peak (Many.Trees.Signed.rawScore hh S A q) q B L) :=
  uniform (raw_on_schedules pm pq room ok pr sec out ready pL) pB

theorem raw_common (ready : RawFast q A) : Common (Many.Trees.Signed.rawScore hh S A q) q :=
  common fun _ pL ↦ raw_on_schedules pm pq room ok pr sec out ready pL

end

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
