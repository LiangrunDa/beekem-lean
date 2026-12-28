module

public import Proofs.BeeKEM.Security.PhaseTrafficLongNever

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

def grouped (bits : Nat → Nat) (M : Nat) (pq : PolyBound q) :=
  Shard.Unary.directory (programs bits (fun _ ↦ M) q (fun _ ↦ 1))
    (PolyBound.const M) pq (size_poly M pq) (PolyBound.const (M+2))
    (ready _ _ _ _ (PolyBound.const M) pq)

variable (A : Sampling.Setup P bits) (ok : A.Fast) (M : Nat) (pq : PolyBound q)
    (correct : Negligible A.error)
include ok correct pq

local notation "team" => (fun _ : Nat ↦ M)
local notation "alg" => grouped bits M pq

theorem raw_main {Z : RawPolicy P bits team σ} {X : Actor.Original P bits team σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T
        (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (FixedCoins.raw alg (time q) A.T A.S A.e (height q) Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (run : Runs (q := q) (Varying.positive q) A.K A.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q X z)) :
    let Y := originals q X
    UniformSmall (Wide.advantage team q (height q) (Varying.positive q) A.K A.e A.S Y) ∧
      Wide.Reliable team q (height q) (Varying.positive q) A.K A.e A.S Y ∧
      UniformSmall (Growth.rawExcess team q (height q) (Varying.positive q) A.K A.e A.S Y) :=
  Shard.Unary.raw_main (D := time q) (hh := Varying.positive q) A ok (PolyBound.const M) pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (programs bits team q (fun _ ↦ 1)) (size_poly M pq) (PolyBound.const (M+2))
    (ready _ _ _ _ (PolyBound.const M) pq)
    hk se out base actor (Shard.Unary.covered run.full)

theorem flex_main {Z : FlexPolicy P bits team q σ} {X : DerivedCode P bits team q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T
        (FixedCoins.flex alg (time q) A.T A.S A.e (height q) Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (run : Runs (q := q) (Varying.positive q) A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :
    let Y := Actor.tagged X
    UniformSmall (Derived.advantage team q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) ∧
      Derived.Reliable team q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode ∧
      UniformSmall (Growth.flexExcess team q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode) :=
  Shard.Unary.flex_main (D := time q) (hh := Varying.positive q) A ok (PolyBound.const M) pq
    (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q)
    (programs bits team q (fun _ ↦ 1)) (size_poly M pq) (PolyBound.const (M+2))
    (ready _ _ _ _ (PolyBound.const M) pq)
    hk se base actor (Shard.Unary.covered run.full)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
