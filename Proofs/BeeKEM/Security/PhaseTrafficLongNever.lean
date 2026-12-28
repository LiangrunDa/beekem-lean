module

public import Proofs.BeeKEM.Security.PhaseTrafficLongFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneStaticSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

open Learning.BatchFit.Prune
open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open Lottery (RawPolicy FlexPolicy)
open Varying (height)
open Oracle
open StaticMasks.Broadcasts (time)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Learning.Teach.Meter (Catalog)

def plain (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  Shard.Unary.directory (Shard.Meter.programs (Catalog.constant m q) bits (fun _ ↦ 1))
    pm pq (PolyBound.const 1) (PolyBound.const 1)
    (Shard.Meter.catalog_ready _ _ (Catalog.constant_ready m q))

variable (A : Sampling.Setup P bits) (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (correct : Negligible A.error)
include ok correct pm pq

local notation "alg" => plain bits pm pq

theorem raw_never {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (privateRun : ∀ z, Wide.NeverCompromise (originals q X z)) :
    let Y := originals q X
    UniformSmall (Wide.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y) ∧
      Wide.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y ∧
      UniformSmall (Growth.rawExcess m q (height q) (Varying.positive q) A.K A.e A.S Y) :=
  Shard.Unary.raw_main (D := time q) (hh := Varying.positive q) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (Shard.Meter.programs (Catalog.constant m q) bits (fun _ ↦ 1))
    (PolyBound.const 1) (PolyBound.const 1) (Shard.Meter.catalog_ready _ _ (Catalog.constant_ready m q))
    hk se out base actor (Shard.Unary.covered (without (fun z _ ↦ privateRun z)))

theorem flex_never {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (privateRun : ∀ z tags, Wide.NeverCompromise (Actor.tagged X z tags)) :
    let Y := Actor.tagged X
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) :=
  Shard.Unary.flex_main (D := time q) (hh := Varying.positive q) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (Shard.Meter.programs (Catalog.constant m q) bits (fun _ ↦ 1))
    (PolyBound.const 1) (PolyBound.const 1) (Shard.Meter.catalog_ready _ _ (Catalog.constant_ready m q))
    hk se base actor (Shard.Unary.covered (without privateRun))

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
