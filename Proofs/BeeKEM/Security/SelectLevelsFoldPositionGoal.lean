module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionKI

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Folded
variable (pL : PolyBound L) (ph : PolyBound h) (small : Negligible S.honestError) {other : Bool}
include room ok

theorem flex_both (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (counts : WithRegistration S q other
    (Threshold.flex pm pq pL (Spot.always m q) S))
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T
        (Many.someSlot (Transfer.meet (CountTests.residual m q L) (uncovered B))) z (clipped q z k)) :=
  Transfer.FlexPass.difference pm pq ok.bits (Transfer.flex_prices pm pq room ok pL counts)
    (flex_rules pm pq room ok sec) (Transfer.prices pm pq L) (report pq (rules pm pq B)) pr fast

include ph small in
theorem flex_intersection (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (counts : WithRegistration S q other
    (Threshold.flex pm pq pL (Spot.always m q) S)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r →
      FlexTest hh S (Transfer.meet (CountTests.residual m q L) (uncovered B)) r :=
  Transfer.FlexPass.intersection pm pq room ok.bits ph small (Transfer.flex_prices pm pq room ok pL counts)
    (flex_rules pm pq room ok sec) (Transfer.prices pm pq L) (report pq (rules pm pq B))

theorem raw_both (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (counts : WithRegistration S q other
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (root : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J))
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q
        (Many.someSlot (Transfer.meet (CountTests.residual m q L) (uncovered B))) z (clipped q z k)) :=
  Transfer.RawPass.difference pm pq ok.bits (Transfer.raw_prices pm pq room ok pL counts root)
    (raw_rules pm pq room ok sec out) (Transfer.prices pm pq L) (report pq (rules pm pq B)) pr fast

include ph small in
theorem raw_intersection (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (counts : WithRegistration S q other
    (Threshold.raw pm pq pL (Spot.always m q) S))
    (root : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (Threshold.root pm pq pL (Spot.always m q) S J)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r →
      RawTest hh S (Transfer.meet (CountTests.residual m q L) (uncovered B)) r :=
  Transfer.RawPass.intersection pm pq room ok.bits ph small (Transfer.raw_prices pm pq room ok pL counts root)
    (raw_rules pm pq room ok sec out) (Transfer.prices pm pq L) (report pq (rules pm pq B))

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
