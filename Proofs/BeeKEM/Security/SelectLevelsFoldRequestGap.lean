module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestBoth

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

variable {C F : Check m q} (pb : PolyBound bits)
    (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq pb

theorem flex_common (first : Transfer.FlexPass hh S (condition pq C))
    (second : Transfer.FlexPass hh S (condition pq F))
    (pr : PolyBound r) (fast : FlexFast T) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (Many.someSlot (common C.bad F.bad)) z (clipped q z k)) := by
  rw [← both_excluded pq C F]
  exact Transfer.flex_transfer pm pq pr pb _ ((first.together pq second).each pq) fast

include room ph small in
theorem flex_common_all (first : Transfer.FlexPass hh S (condition pq C))
    (second : Transfer.FlexPass hh S (condition pq F)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (common C.bad F.bad) r :=
  ((first.together pq second).each pq).all pm pq room pb ph small (both_include pq C F)

theorem raw_common (first : Transfer.RawPass hh S (condition pq C))
    (second : Transfer.RawPass hh S (condition pq F))
    (pr : PolyBound r) (fast : RawFast q A) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (Many.someSlot (common C.bad F.bad)) z (clipped q z k)) := by
  rw [← both_excluded pq C F]
  exact Transfer.raw_transfer pm pq pr pb _ ((first.together pq second).each pq) fast

include room ph small in
theorem raw_common_all (first : Transfer.RawPass hh S (condition pq C))
    (second : Transfer.RawPass hh S (condition pq F)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (common C.bad F.bad) r :=
  ((first.together pq second).each pq).all pm pq room pb ph small (both_include pq C F)

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
