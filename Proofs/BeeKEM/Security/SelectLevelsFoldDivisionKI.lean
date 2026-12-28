module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionJoint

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} (pb : PolyBound bits)
    (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq pb

theorem FlexPass.ki (proofs : FlexPass hh S D) (inc : Includes D u) (pr : PolyBound r) :
    Binary.Universal.TaggedKI hh S m q r ↔ FlexTest hh S u r := by
  refine ⟨Padded.Direct.Multiple.flex_necessary,?_⟩
  intro pass σ T fast
  have same := flex_transfer pm pq pr pb D proofs fast
  obtain ⟨w,ε,small,yes,low⟩ := flex_windows pq inc same
  exact ⟨_,small.add (pass _ w (FinalTests.flex_fast pq fast _ w.pos) yes),low⟩

include room ph small in
theorem FlexPass.all (proofs : FlexPass hh S D) (inc : Includes D u) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S u r := by
  rw [Target.flex_all pm pb pq ph room small,← Target.flex_ki_iff pm pb pq]
  exact ⟨fun all r pr ↦ Padded.Direct.Multiple.flex_necessary (all pr),fun all _ pr ↦
    (FlexPass.ki pm pq pb proofs inc pr).mpr (all _ pr)⟩

theorem RawPass.ki (proofs : RawPass hh S D) (inc : Includes D u) (pr : PolyBound r) :
    Binary.Universal.PlainKI hh S m q r ↔ RawTest hh S u r := by
  refine ⟨Padded.Direct.Multiple.raw_necessary,?_⟩
  intro pass σ A fast
  have same := raw_transfer pm pq pr pb D proofs fast
  obtain ⟨w,ε,small,yes,low⟩ := raw_windows pq inc same
  exact ⟨_,small.add (pass _ w (FinalTests.raw_fast pq fast _ w.pos) yes),low⟩

include room ph small in
theorem RawPass.all (proofs : RawPass hh S D) (inc : Includes D u) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S u r := by
  rw [Target.raw_all pm pb pq ph room small,← Target.raw_ki_iff pm pb pq]
  exact ⟨fun all r pr ↦ Padded.Direct.Multiple.raw_necessary (all pr),fun all _ pr ↦
    (RawPass.ki pm pq pb proofs inc pr).mpr (all _ pr)⟩

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
