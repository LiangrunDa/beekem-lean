module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeKI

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

namespace OriginalBudget

open Phase.Private.Window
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

open Padded.Direct.Multiple (FlexTest RawTest)
variable {u : Many.Test m q} (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

theorem flex_all (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (closed : Closed B) (inc : Includes B u) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S u r := by
  rw [Target.flex_all pm ok.bits pq ph room small,← Target.flex_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ Padded.Direct.Multiple.flex_necessary (all pr),fun all _ pr ↦
    (flex_ki pm pq room ok pr sec closed inc).mpr (all _ pr)⟩

theorem raw_all (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (closed : Closed B) (inc : Includes B u) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S u r := by
  rw [Target.raw_all pm ok.bits pq ph room small,← Target.raw_ki_iff pm ok.bits pq]
  exact ⟨fun all r pr ↦ Padded.Direct.Multiple.raw_necessary (all pr),fun all _ pr ↦
    (raw_ki pm pq room ok pr sec out closed inc).mpr (all _ pr)⟩

end OriginalBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
