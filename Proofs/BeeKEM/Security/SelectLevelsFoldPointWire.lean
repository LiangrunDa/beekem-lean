module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointIdeal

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

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

namespace Groups

open RunBook.Restriction
open Branching.Removal (Solves)
open TracePlan (LocalPeers members people)
variable {good : Slot Q → Transcript (User M) → Prop}

namespace Positions

open TracePlan (InitialClear)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)
variable {color : User M → Fin d} {ρ : Personal.Position.Names M Q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

variable {B₀ : Paper.Wire S} (cheap : B₀.Fast)
include cheap

section
variable (sec : WireRegistration B₀ q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

theorem flex_rounds (ready : FlexFast T) (ok₀ : Rounds q d (flexRows hh S T)) :
    FlexSecure hh S T :=
  Groups.flex_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) ready
    (ok₀.admits pq)

theorem flex_intact (ready : FlexFast T) (ok₀ : Intact q d (flexRows hh S T)) :
    FlexSecure hh S T :=
  Groups.flex_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) ready
    (ok₀.admits pq)

theorem flex_listed (ready : FlexFast T) (pl : PolyBound L)
    (ok₀ : Listed q (fun _ ↦ d) L true (flexRows hh S T)) :
    FlexSecure hh S T :=
  Groups.flex_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) ready
    (ok₀.fixed pq pl)

end

section
variable (sec : WireRegistration B₀ q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_rounds (ready : RawFast q A) (ok₀ : Rounds q d (rawRows hh S A q)) :
    RawSecure hh S A q :=
  Groups.raw_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) out ready
    (ok₀.admits pq)

theorem raw_intact (ready : RawFast q A) (ok₀ : Intact q d (rawRows hh S A q)) :
    RawSecure hh S A q :=
  Groups.raw_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) out ready
    (ok₀.admits pq)

theorem raw_listed (ready : RawFast q A) (pl : PolyBound L)
    (ok₀ : Listed q (fun _ ↦ d) L true (rawRows hh S A q)) :
    RawSecure hh S A q :=
  Groups.raw_secure pm pq room ok pr ph small ((wire_iff_registered ok pq cheap).mp sec) out ready
    (ok₀.fixed pq pl)

end

end Positions

end Groups

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
