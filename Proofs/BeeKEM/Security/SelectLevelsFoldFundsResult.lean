module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFundsOptions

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
    {R : Nat → Nat} {d : Nat}
include pm pq room ok pr ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_low (ready : FlexFast T) (good : ∀ s, FlexLate hh S u s T)
    (free : Past.clear u) (low : Past.affordable u) : FlexSecure hh S T :=
  FlexAlong.secure pm pq room pr ph small
    (flex_affordable pm pq room ok sec free low) ready good

theorem flex_alone (ready : FlexFast T)
    (good : ∀ s, FlexLate hh S (alone m q) s T) : FlexSecure hh S T :=
  flex_low pm pq room ok pr ph small sec ready good
    (alone_few m q).none ((alone_few m q).cost pq)

theorem flex_views (ready : FlexFast T)
    (good : ∀ s, FlexLate hh S (localSafe m q) s T) : FlexSecure hh S T :=
  flex_low pm pq room ok pr ph small sec ready good
    (local_clear m q) ((local_few m q).cost pq)

theorem flex_options (ready : FlexFast T) (fit : Past.fits q R)
    (good : ∀ s, FlexLate hh S (options m q R d) s T) : FlexSecure hh S T :=
  flex_low pm pq room ok pr ph small sec ready good
    (options_clear m q R d) (options_fee m pq fit d)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_low (ready : RawFast q A) (good : ∀ s, RawLate hh S u s A)
    (free : Past.clear u) (low : Past.affordable u) : RawSecure hh S A q :=
  RawAlong.secure pm pq room pr ph small
    (raw_affordable pm pq room ok sec out free low) ready good

theorem raw_alone (ready : RawFast q A)
    (good : ∀ s, RawLate hh S (alone m q) s A) : RawSecure hh S A q :=
  raw_low pm pq room ok pr ph small sec out ready good
    (alone_few m q).none ((alone_few m q).cost pq)

theorem raw_views (ready : RawFast q A)
    (good : ∀ s, RawLate hh S (localSafe m q) s A) : RawSecure hh S A q :=
  raw_low pm pq room ok pr ph small sec out ready good
    (local_clear m q) ((local_few m q).cost pq)

theorem raw_options (ready : RawFast q A) (fit : Past.fits q R)
    (good : ∀ s, RawLate hh S (options m q R d) s A) : RawSecure hh S A q :=
  raw_low pm pq room ok pr ph small sec out ready good
    (options_clear m q R d) (options_fee m pq fit d)

end

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
