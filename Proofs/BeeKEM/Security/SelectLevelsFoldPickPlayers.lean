module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickOne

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

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.flex pm pq S))
include sec

omit ph small in
theorem flex_uniform (ready : FlexFast T) :
    Uniform (Many.Trees.Signed.flexScore hh S T) q :=
  uniform pm pq (flex_tested pm pq room ok pr sec ready) (Many.Trees.Signed.flex_add hh S T)

omit ph small in
theorem flex_small (all : FlexAll hh S m q) (ready : FlexFast T) :
    Small (Many.Trees.Signed.flexScore hh S T) q :=
  Choice.small (flex_uniform pm pq room ok pr sec ready)
    (Groups.flex_tests pq pr all ready) (Many.Trees.Signed.flex_add hh S T)

theorem flex_sufficient (ready : FlexFast T) {D : Rule m q}
    (low : One (Many.Trees.Signed.flexScore hh S T) q D) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have whole := (window_iff ..).mpr (restore (flex_uniform pm pq room ok pr sec ready) low)
  apply flex_finish pm pq room ph small
  rw [Phase.Private.flex_eq]
  refine whole.mono fun z k _ ↦ ?_
  unfold magnitude
  rw [Disclosure.flex_capped (q := q) hh S T z k,Many.flex_accept hh S T z (clipped q z k)]
  exact le_rfl

end

section
variable (sec : WithRegistration S q reveal (ByRequest.FixedPolicy.raw pm pq S))
    (out : ∀ J : ByRequest.FixedPolicy.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.FixedPolicy.root pm pq S J))
include sec out

omit ph small in
theorem raw_uniform (ready : RawFast q A) :
    Uniform (Many.Trees.Signed.rawScore hh S A q) q :=
  uniform pm pq (raw_tested pm pq room ok pr sec out ready) (Many.Trees.Signed.raw_add hh S A q)

omit ph small in
theorem raw_small (all : RawAll hh S m q) (ready : RawFast q A) :
    Small (Many.Trees.Signed.rawScore hh S A q) q :=
  Choice.small (raw_uniform pm pq room ok pr sec out ready)
    (Groups.raw_tests pq pr all ready) (Many.Trees.Signed.raw_add hh S A q)

theorem raw_sufficient (ready : RawFast q A) {D : Rule m q}
    (low : One (Many.Trees.Signed.rawScore hh S A q) q D) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have whole := (window_iff ..).mpr (restore (raw_uniform pm pq room ok pr sec out ready) low)
  apply raw_finish pm pq room ph small
  rw [Phase.Private.raw_eq]
  refine whole.mono fun z k _ ↦ ?_
  unfold magnitude
  rw [Disclosure.raw_capped (q := q) hh S A z k,Many.raw_accept hh S A q z (clipped q z k)]
  exact le_rfl

end

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
