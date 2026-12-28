module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

open Varying (height)
open Lottery.Audit (RawClass FlexClass)
open Oracle
open Teach.Meter (Catalog)

abbrev one (q : Nat → Nat) : Cuts q (fun _ ↦ 1) := fun z ↦ Partition.whole (q z+1)

abbrev time (q : Nat → Nat) : Grouped.Meter.Schedules (one q) :=
  fun z ↦ Phase.Meter.whole (q z+1)

def constantCode (bits m q : Nat → Nat) :=
  Greedy.Meter.programs (Catalog.constant m q) bits (fun _ ↦ 1)

theorem ready (bits m q : Nat → Nat) : Greedy.Meter.Ready (constantCode bits m q) :=
  Greedy.Meter.catalog_ready _ _ _ (Catalog.constant_ready m q)

variable {P : Nat → Suite} {bits q unit : Nat → Nat}
    (M : Nat) (A : Sampling.Setup P bits) (pu : PolyBound unit) (pq : PolyBound q)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

local notation "m0" => (fun _ : Nat ↦ M)

noncomputable def rawDir :=
  FixedCoins.raw (Sampling.Normalized.catalog (constantCode bits m0 q) pq
    (PolyBound.const 1) (ready ..)) (time q) A.T A.S A.e (height q) (rawPolicy A pu m0 q)

noncomputable def flexDir :=
  FixedCoins.flex (Sampling.Normalized.catalog (constantCode bits m0 q) pq
    (PolyBound.const 1) (ready ..)) (time q) A.T A.S A.e (height q) (flexPolicy A pu m0 q) A.enc

variable (ok : A.Fast) (correct : Negligible A.error)
include ok correct

theorem raw_secure
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawDir M A pu pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawDir M A pu pq)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (rawDir M A pu pq))) :
    let L := protocol q (height q) (Varying.positive q) A.K A.e A.S M
    let good := RawClass (rawPolicy A pu m0 q) q
    L.experiment.Secure good ∧ ∀ X, good X →
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) :=
  Sampling.Normalized.raw_secure (D := time q) (V := constantCode bits m0 q)
    (Z := rawPolicy A pu m0 q) A ok pq (PolyBound.const 1) (PolyBound.const 1) correct
    (Grouped.Meter.whole_timely q) (ready ..) hk se out ⟨rfl,rfl,rfl⟩
    (fun _ ↦ raw_bounded A pu)

theorem flex_secure
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexDir M A pu pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexDir M A pu pq))) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    let good := fun X ↦ FlexClass (flexPolicy A pu m0 q) (Derived.actors X)
    L.Secure good ∧ ∀ X, good X →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) :=
  Sampling.Normalized.flex_secure (D := time q) (V := constantCode bits m0 q)
    (Z := flexPolicy A pu m0 q) A ok pq (PolyBound.const 1) (PolyBound.const 1) correct
    (Grouped.Meter.whole_timely q) (ready ..) hk se ⟨rfl,rfl,rfl⟩
    (fun _ ↦ flex_bounded A pu)

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
