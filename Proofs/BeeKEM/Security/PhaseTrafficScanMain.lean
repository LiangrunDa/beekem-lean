module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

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

namespace Family

variable {L W : Nat → Nat}
variable (A : Sampling.Setup P bits) (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (correct : Negligible A.error) (T : Family m q L W) (pL : PolyBound L) (pW : PolyBound W)
    (fast : T.Fast)
include ok correct pm pq

def directory :=
  Shard.Unary.directory (T.programs bits (fun _ ↦ 1))
    pm pq pL pW (T.ready _ _ pm pq pL fast)

local notation "alg" => directory (bits := bits) pm pq T pL pW fast

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (run : T.Runs (Varying.positive q) A.K A.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q X z)) :
    let Y := originals q X
    UniformSmall (Wide.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y) ∧
      Wide.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y ∧
      UniformSmall (Growth.rawExcess m q (height q) (Varying.positive q) A.K A.e A.S Y) :=
  Shard.Unary.raw_main (D := time q) (hh := Varying.positive q) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (T.programs bits (fun _ ↦ 1)) pL pW (T.ready _ _ pm pq pL fast)
    hk se out base actor (Shard.Unary.covered (full run))

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (run : T.Runs (Varying.positive q) A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :
    let Y := Actor.tagged X
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) :=
  Shard.Unary.flex_main (D := time q) (hh := Varying.positive q) A ok pm pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (T.programs bits (fun _ ↦ 1)) pL pW (T.ready _ _ pm pq pL fast)
    hk se base actor (Shard.Unary.covered (full run))

end Family

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
