module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVaryPlayers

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

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

namespace Vary

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def FlexChecks (hh : ∀ z, 0 < h z) (S : Setup P bits) (m : Nat → Nat) (pq : PolyBound q)
    (C : Score m → Law m → PolyBound q → Prop) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → C (Many.Trees.Signed.flexScore hh S T) (Many.flexWeights hh S T) pq

def RawChecks (hh : ∀ z, 0 < h z) (S : Setup P bits) (m : Nat → Nat) (pq : PolyBound q)
    (C : Score m → Law m → PolyBound q → Prop) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r),
    RawFast q A → C (Many.Trees.Signed.rawScore hh S A q) (Many.rawWeights hh S A q) pq

variable (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

theorem flex_all : FlexAll hh S m q ↔ FlexChecks hh S m pq Grouped := by
  constructor
  · intro all r pr σ T ready
    exact flex_grouped pm pq room ok pr sec all ready
  intro good r pr σ T ready
  exact flex_sufficient pm pq room ok pr ph small sec ready (good pr T ready).some

theorem flex_one : FlexAll hh S m q ↔ FlexChecks hh S m pq SomeLevel := by
  constructor
  · intro all r pr σ T ready
    exact (flex_grouped pm pq room ok pr sec all ready).some
  intro good r pr σ T ready
  exact flex_sufficient pm pq room ok pr ph small sec ready (good pr T ready)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

theorem raw_all : RawAll hh S m q ↔ RawChecks hh S m pq Grouped := by
  constructor
  · intro all r pr σ A ready
    exact raw_grouped pm pq room ok pr sec out all ready
  intro good r pr σ A ready
  exact raw_sufficient pm pq room ok pr ph small sec out ready (good pr A ready).some

theorem raw_one : RawAll hh S m q ↔ RawChecks hh S m pq SomeLevel := by
  constructor
  · intro all r pr σ A ready
    exact (raw_grouped pm pq room ok pr sec out all ready).some
  intro good r pr σ A ready
  exact raw_sufficient pm pq room ok pr ph small sec out ready (good pr A ready)

end

end Vary

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
