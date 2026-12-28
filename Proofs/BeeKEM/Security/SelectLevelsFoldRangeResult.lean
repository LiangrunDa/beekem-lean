module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeSum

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

namespace Price

open ByRequest.Static.Shape (Counts bill encode)
open Finset
variable {g : Score m} {j l : Nat}

def SmallVariation (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ UniformSmall (fun z k ↦ variationAt g q z (clipped q z k) (z^(R z)))

theorem small_variation (pm : PolyBound m) (pq : PolyBound q) (all : Tables g q)
    (add : ∀ z k, Additive (g z k)) : SmallVariation g q := by
  obtain ⟨R,grow,ε,small,high⟩ := all
  refine ⟨R,grow,_,(small.add small).mul_poly (size_poly pm pq),fun z k pos ↦ ?_⟩
  apply variation_bound (add z (clipped q z k))
  intro j le
  rw [← accepts_eq]
  exact high z _ (clipped_pos q z pos) (clipped_le q z k) _ (valid (m z) le)

end Price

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

theorem flex_tables (ready : FlexFast T) : Tables (Many.Trees.Signed.flexScore hh S T) q :=
  tables pm pq fun _ pL ↦ flex_on_schedules pm pq room ok pr sec ready pL

theorem flex_variation (ready : FlexFast T) : Price.SmallVariation (Many.Trees.Signed.flexScore hh S T) q :=
  Price.small_variation pm pq (flex_tables pm pq room ok pr sec ready)
    (Many.Trees.Signed.flex_add hh S T)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_tables (ready : RawFast q A) : Tables (Many.Trees.Signed.rawScore hh S A q) q :=
  tables pm pq fun _ pL ↦ raw_on_schedules pm pq room ok pr sec out ready pL

theorem raw_variation (ready : RawFast q A) : Price.SmallVariation (Many.Trees.Signed.rawScore hh S A q) q :=
  Price.small_variation pm pq (raw_tables pm pq room ok pr sec out ready)
    (Many.Trees.Signed.raw_add hh S A q)

end

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
