module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoolCompare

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

theorem flex_groups (ready : FlexFast T) : Simultaneous (Many.Trees.Signed.flexScore hh S T) q :=
  simultaneous pm pq (flex_common pm pq room ok pr sec ready)
    (Many.Trees.Signed.flex_add hh S T)

theorem flex_balance (ready : FlexFast T)
    (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q)
    (L : Limits) {B : Nat → Nat} (pB : PolyBound B)
    (le : ∀ z k, 1 ≤ k → k ≤ q z+2 → L z k ≤ B z) :
    WindowSmall q (variation d (FinalTests.event F) G (Many.Trees.Signed.flexScore hh S T)) ↔
      WindowSmall q (variation d (rest F L) G (Many.Trees.Signed.flexScore hh S T)) := by
  obtain ⟨_,grow,_,small,cmp⟩ := flex_groups (hh := hh) pm pq room ok pr sec ready
  exact cmp.iff_rest d G F small (bounded grow pB le)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_groups (ready : RawFast q A) : Simultaneous (Many.Trees.Signed.rawScore hh S A q) q :=
  simultaneous pm pq (raw_common pm pq room ok pr sec out ready)
    (Many.Trees.Signed.raw_add hh S A q)

theorem raw_balance (ready : RawFast q A)
    (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q)
    (L : Limits) {B : Nat → Nat} (pB : PolyBound B)
    (le : ∀ z k, 1 ≤ k → k ≤ q z+2 → L z k ≤ B z) :
    WindowSmall q (variation d (FinalTests.event F) G (Many.Trees.Signed.rawScore hh S A q)) ↔
      WindowSmall q (variation d (rest F L) G (Many.Trees.Signed.rawScore hh S A q)) := by
  obtain ⟨_,grow,_,small,cmp⟩ := raw_groups (hh := hh) pm pq room ok pr sec out ready
  exact cmp.iff_rest d G F small (bounded grow pB le)

end

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
