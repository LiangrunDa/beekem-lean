module

public import Proofs.BeeKEM.Security.PhaseCostPrunePeelFamily
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory Oracle
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open FixedCoins (raw flex)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open Residual (Amount magnitude)
open Peel.Meter (Software directory sameTraining adequate)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {hh : ∀ z, 0 < h z}
    {F : Fields bits m q N W} {C : Actions bits m q N} {err : Amount}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Sampling.Setup P bits) (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pn : PolyBound N) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (correct : Negligible A.error) (load : Timely D) (V : Software F C)
    (pos : ∀ z, 0 < B z) (pB : PolyBound B) (pW : PolyBound W) (fast : Meter.Fast V)

include ok pm pq ph pn room correct load

local notation "alg" => directory V pos pm pq pB pW fast

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw alg D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw alg D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw alg D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (rare : UniformSmall (magnitude err)) (train : Peel.Supported J hh A.K A.e
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) F C A.S B err) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X)) :=
  Sampling.Unary.raw_main (U := alg) (D := D) (hh := hh) A ok pm pq ph pn room correct load
    (sameTraining V pos pm pq pB pW fast) hk se out base actor
    (adequate V pos pm pq pB pW fast (fun z _ ↦ Actor.originals_limit q X z) rare train)

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex alg D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex alg D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (rare : UniformSmall (magnitude err)) (train : Peel.Supported J hh A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) F C A.S B err) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) :=
  Sampling.Unary.flex_main (U := alg) (D := D) (hh := hh) A ok pm pq ph pn room correct load
    (sameTraining V pos pm pq pB pW fast) hk se base actor
    (adequate V pos pm pq pB pW fast (Actor.tagged_limit X) rare train)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel
