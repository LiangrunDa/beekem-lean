module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInviteSeries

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

namespace Invitations

open Live.Growing
open Broadcast.CommonRound
open Pack (throughRow Serial issued)

open Varying (height)
open Oracle
open Wide.Select.Meter.Actor (originals)

variable {P : Nat → Suite} {bits m q unit u : Nat → Nat}

def index (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  Shard.Unary.directory (grouped bits m q (fun _ ↦ 1)) pm pq
    (pm.add (PolyBound.const 1)) (PolyBound.const 2) (price _ _ _ _ pq)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Sampling.Setup P bits) (pu : PolyBound unit) (pm : PolyBound m) (pq : PolyBound q)

noncomputable def rawTests :=
  FixedCoins.raw (index bits pm pq) (time q) A.T A.S A.e (height q) (rawPolicy A pu m q)

noncomputable def flexTests :=
  FixedCoins.flex (index bits pm pq) (time q) A.T A.S A.e (height q) (policy A pu m q) A.enc

variable (ok : A.Fast) (correct : Negligible A.error)
include ok correct

theorem raw_main (X : Direct P bits m) (cheap : PolyBound u) (cost : DirectCost X q u)
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pu pm pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pu pm pq)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (rawTests A pu pm pq))) :
    let Y := originals q (rawCode X)
    UniformSmall (Wide.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y) ∧
      Wide.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y ∧
      UniformSmall (Growth.rawExcess m q (height q) (Varying.positive q) A.K A.e A.S Y) :=
  Shard.Unary.raw_main (D := time q) (hh := Varying.positive q) (Z := rawPolicy A pu m q)
    A ok pm pq (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q) (grouped bits m q (fun _ ↦ 1))
    (pm.add (PolyBound.const 1)) (PolyBound.const 2) (price _ _ _ _ pq)
    hk se out ⟨rfl,rfl,rfl⟩ (allow_raw A pu X cheap cost)
    (Shard.Unary.covered (raw_full X (fun z ↦ (cost z).1)))

theorem flex_main (X : Announced P bits m q) (cheap : PolyBound u) (cost : AnnouncedCost X u)
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pu pm pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pu pm pq))) :
    let Y := Actor.tagged (flexCode X)
    UniformSmall (Derived.advantage m q (height q) (Varying.positive q) A.K A.e A.S Y
      A.enc A.decode) ∧
      Derived.Reliable m q (height q) (Varying.positive q) A.K A.e A.S Y A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q (height q) (Varying.positive q) A.K A.e A.S Y
        A.enc A.decode) :=
  Shard.Unary.flex_main (D := time q) (hh := Varying.positive q) (Z := policy A pu m q)
    A ok pm pq (Varying.poly_height pq) (PolyBound.const 1) (fun _ ↦ Nat.lt_succ_self _)
    correct (Grouped.Meter.whole_timely q) (grouped bits m q (fun _ ↦ 1))
    (pm.add (PolyBound.const 1)) (PolyBound.const 2) (price _ _ _ _ pq)
    hk se ⟨rfl,rfl,rfl⟩ (allow_flex A pu X cheap cost)
    (Shard.Unary.covered (flex_full X (fun z t ↦ (cost z t).2.1)))

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
