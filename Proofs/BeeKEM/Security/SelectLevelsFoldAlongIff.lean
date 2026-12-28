module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongBack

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

theorem from_core (u : Many.Test m q) : Output.Sub (core u) u := by
  refine ⟨0,fun z k _ _ _ i t run hit ok ↦ ?_⟩
  have refl : Follows t t := ⟨rfl,(Survives.visible t).edits,fun _ ↦ id⟩
  exact ok run refl hit

include pm pq room ok

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_core_iff : FlexTarget hh S u ↔ FlexAlong hh S (core u) := by
  refine ⟨?_,flex_back⟩
  rintro check r pr σ T ready s ⟨N,good⟩
  have pass := ByRequest.Static.flex_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec
  exact flex_along pm pq ok.bits pr pass (ByRequest.Static.includes pm pq)
    ((meet_left ..).flex pq ((after_image N u).flex pq check)) ready good

theorem flex_stable_iff (keep : Stable u) : FlexTarget hh S u ↔ FlexAlong hh S u := by
  rw [flex_core_iff pm pq room ok sec]
  exact ⟨fun all ↦ all.mono (to_core keep),fun all ↦ all.mono (from_core u)⟩

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_core_iff : RawTarget hh S u ↔ RawAlong hh S (core u) := by
  refine ⟨?_,raw_back⟩
  rintro check r pr σ A ready s ⟨N,good⟩
  have pass := ByRequest.Static.raw_prices (hh := hh) pm pq room ok (PolyBound.const 0) sec out
  exact raw_along pm pq ok.bits pr pass (ByRequest.Static.includes pm pq)
    ((meet_left ..).raw pq ((after_image N u).raw pq check)) ready good

theorem raw_stable_iff (keep : Stable u) : RawTarget hh S u ↔ RawAlong hh S u := by
  rw [raw_core_iff pm pq room ok sec out]
  exact ⟨fun all ↦ all.mono (to_core keep),fun all ↦ all.mono (from_core u)⟩

end

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
