module

public import Proofs.BeeKEM.Security.PhasePrivateShard
public import Proofs.BeeKEM.Security.PhaseTrafficLongNever
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (D : Schedules J) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (c : Algorithm bits m q N) (d : Nat)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (rawTotal flexTotal magnitude)
open Randomize (product)
open Learning.Joint (perStage)
open Learning.BatchFit.Prune.Sampling.Unary (residual)
open Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)

open Oracle.RandomBits (SameTraining)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {U : Algorithms ι bits m q N} {unit : Nat → Nat}

open Filtered.Direct (schedule)
open Traffic.LongWindow (plain without)
open Learning.Teach.Meter (Catalog)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (correct : Negligible S.error)

include ok pm pq ph pr pu correct

local notation "catalogue" => (Shard.Meter.programs (Catalog.constant m q) bits (fun _ ↦ 1))
local notation "ready" => (Shard.Meter.catalog_ready _ _ (Catalog.constant_ready m q))

theorem raw_never
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (raw (schedule q) hh S room A (plain bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (raw (schedule q) hh S room A (plain bits pm pq) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (raw (schedule q) hh S room A (plain bits pm pq) unit)))
    (active : RawFast q A)
    (behavior : ∀ z u, Wide.NeverCompromise ((A z u).value.player (q z+1))) :
    RawSecure hh S A q :=
  raw_secure (U := plain bits pm pq) (schedule q) hh S room A ok pm pq ph
    (PolyBound.const 1) pr pu (Grouped.Meter.whole_timely q)
    (Shard.Unary.sameTraining catalogue pm pq (PolyBound.const 1) (PolyBound.const 1) ready)
    correct hk se out active
    (shards catalogue pm pq (PolyBound.const 1) (PolyBound.const 1) ready
      (fun i z _ ↦ Actor.originals_limit q (fix A i) z)
      (fun _ ↦ without (fun z _ ↦ behavior z _)))

theorem flex_never
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (flex (schedule q) hh S room T (plain bits pm pq) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (flex (schedule q) hh S room T (plain bits pm pq) unit)))
    (active : FlexFast T)
    (behavior : ∀ z u tags, Wide.NeverCompromise (Actor.select (T z u).value tags)) :
    FlexSecure hh S T :=
  flex_secure (U := plain bits pm pq) (schedule q) hh S room T ok pm pq ph
    (PolyBound.const 1) pr pu (Grouped.Meter.whole_timely q)
    (Shard.Unary.sameTraining catalogue pm pq (PolyBound.const 1) (PolyBound.const 1) ready)
    correct hk se active
    (shards catalogue pm pq (PolyBound.const 1) (PolyBound.const 1) ready
      (fun i ↦ Actor.tagged_limit (fix T i))
      (fun _ ↦ without (fun z tags ↦ behavior z _ tags)))

end Proofs.BeeKEM.Security.Live.Phase.Private
