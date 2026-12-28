module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFullBack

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

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexChecks (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat)
    (C : Score m → (Nat → Nat) → Prop) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r),
    FlexFast T → C (Many.Trees.Signed.flexScore hh S T) q

def RawChecks (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q : Nat → Nat)
    (C : Score m → (Nat → Nat) → Prop) :=
  ∀ {r : Nat → Nat}, PolyBound r → ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r),
    RawFast q A → C (Many.Trees.Signed.rawScore hh S A q) q

section
variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_single (all : FlexChecks hh S m q Grouped) : FlexChecks hh S m q One := by
  intro r pr σ T ready
  have full : Grouped (Many.Trees.Signed.flexScore hh S T) q := all pr T ready
  exact full.slow (Spot.always m q)

theorem raw_single (all : RawChecks hh S m q Grouped) : RawChecks hh S m q One := by
  intro r pr σ A ready
  have full : Grouped (Many.Trees.Signed.rawScore hh S A q) q := all pr A ready
  exact full.slow (Spot.always m q)

end

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (ph : PolyBound h) (small : Negligible S.honestError)

include pm pq in
theorem flex_forward (all : FlexAll hh S m q) : FlexChecks hh S m q Grouped :=
  fun {_} pr {_} T ready ↦ (flex_tests pq pr all ready).grouped pm pq
    (Many.Trees.Signed.flex_add hh S T)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include pm pq room ok ph small sec

theorem flex_sufficient (one : FlexChecks hh S m q One) : FlexAll hh S m q := by
  intro r pr σ T ready
  exact flex_finish pm pq room ph small
    (flex_one (flex_groups pm pq room ok pr sec ready) (one pr T ready))

theorem flex_all : FlexAll hh S m q ↔ FlexChecks hh S m q Grouped :=
  ⟨flex_forward pm pq,fun all ↦ flex_sufficient pm pq room ok ph small sec (flex_single all)⟩

theorem flex_all_iff : FlexAll hh S m q ↔ FlexChecks hh S m q One :=
  ⟨fun all ↦ flex_single (flex_forward pm pq all),
    flex_sufficient pm pq room ok ph small sec⟩

end

include pm pq in
theorem raw_forward (all : RawAll hh S m q) : RawChecks hh S m q Grouped :=
  fun {_} pr {_} A ready ↦ (raw_tests pq pr all ready).grouped pm pq
    (Many.Trees.Signed.raw_add hh S A q)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include pm pq room ok ph small sec out

theorem raw_sufficient (one : RawChecks hh S m q One) : RawAll hh S m q := by
  intro r pr σ A ready
  exact raw_finish pm pq room ph small
    (raw_one (raw_groups pm pq room ok pr sec out ready) (one pr A ready))

theorem raw_all : RawAll hh S m q ↔ RawChecks hh S m q Grouped :=
  ⟨raw_forward pm pq,fun all ↦ raw_sufficient pm pq room ok ph small sec out (raw_single all)⟩

theorem raw_all_iff : RawAll hh S m q ↔ RawChecks hh S m q One :=
  ⟨fun all ↦ raw_single (raw_forward pm pq all),
    raw_sufficient pm pq room ok ph small sec out⟩

end

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
