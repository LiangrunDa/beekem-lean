module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTrackUniform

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_image (ready : FlexFast T) (good : FlexOn hh S u T)
    (check : FlexTarget hh S (image u)) : UniformSmall (flexKI S hh T) :=
  flex_uniform pm pq ok.bits pr
    (ByRequest.Static.flex_prices pm pq room ok (PolyBound.const 0) sec)
    (ByRequest.Static.includes pm pq) ((meet_left ..).flex pq check) ready good

include ph small in
theorem flex_secure (ready : FlexFast T) (good : FlexOn hh S u T)
    (keep : Stable u) (check : FlexTarget hh S u) : FlexSecure hh S T :=
  flex_finish pm pq room ph small
    (flex_image pm pq room ok pr sec ready good (keep.projected.flex pq check))

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_image (ready : RawFast q A) (good : RawOn hh S u A)
    (check : RawTarget hh S (image u)) : UniformSmall (rawKI S hh A q) :=
  raw_uniform pm pq ok.bits pr
    (ByRequest.Static.raw_prices pm pq room ok (PolyBound.const 0) sec out)
    (ByRequest.Static.includes pm pq) ((meet_left ..).raw pq check) ready good

include ph small in
theorem raw_secure (ready : RawFast q A) (good : RawOn hh S u A)
    (keep : Stable u) (check : RawTarget hh S u) : RawSecure hh S A q :=
  raw_finish pm pq room ph small
    (raw_image pm pq room ok pr sec out ready good (keep.projected.raw pq check))

end

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
