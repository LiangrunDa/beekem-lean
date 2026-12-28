module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderCheck
public import Proofs.BeeKEM.Security.SelectLevelsInstantBudgets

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

open Forecast (expanded)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room ok

section
variable (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (pass : FlexRefusal (Varying.positive (expanded m q)) S m (expanded m q))
include sec pass

theorem flex_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) :
    Target.FlexTest hh S m q :=
  Immediate.flex_full pm pq room
    (flex_check pm (Forecast.poly pm pq) ok sec pass) few

theorem flex_local (ph : PolyBound h) (small : Negligible S.honestError)
    (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : FlexAll hh S m q :=
  (Target.flex_all pm ok.bits pq ph room small).mpr
    (flex_full pm pq room ok sec pass few)

theorem flex_short (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.FlexTest hh S m q :=
  Immediate.flex_short pm pq room
    (flex_check pm (Forecast.poly pm pq) ok sec pass) size

end

section
variable (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ a : PlainRun P bits m (expanded m q),
      RandomBits.Unary.Root S.S S.T (expanded m q) S.e (plainRoot pm (Forecast.poly pm pq) S a))
    (pass : RawRefusal (Varying.positive (expanded m q)) S m (expanded m q))
include sec out pass

theorem raw_full (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) :
    Target.RawTest hh S m q :=
  Immediate.raw_full pm pq room
    (raw_check pm (Forecast.poly pm pq) ok sec out pass) few

theorem raw_local (ph : PolyBound h) (small : Negligible S.honestError)
    (few : PolyBound (fun z ↦ (q z+2)^(m z+1))) : RawAll hh S m q :=
  (Target.raw_all pm ok.bits pq ph room small).mpr
    (raw_full pm pq room ok sec out pass few)

theorem raw_short (size : PolyBound (fun z ↦ 2^(q z+1))) :
    Target.RawTest hh S m q :=
  Immediate.raw_short pm pq room
    (raw_check pm (Forecast.poly pm pq) ok sec out pass) size

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
