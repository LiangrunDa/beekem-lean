module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDActive
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Lottery (RawPolicy FlexPolicy)
open Oracle
open FixedCoins (raw flex)
open Sampling (Setup)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h : Nat → Nat}
    {hh : ∀ z, 0 < h z}

def single (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :
    FixedCoins.Algorithms Nat bits m q (fun _ ↦ 1) :=
  directory bits _ pm pq

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (correct : Negligible A.error)

include ok pm pq ph room correct

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw (single bits pm pq) (Direct.schedule q) A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw (single bits pm pq) (Direct.schedule q) A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw (single bits pm pq) (Direct.schedule q) A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (scope : Usable (Direct.cuts q) hh A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) :
    (UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Wide.Growth.rawExcess m q h hh A.K A.e A.S (originals q X))) ↔
      Tally.FiniteBalance q (Direct.records (q := q) A hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) :=
  Direct.raw_main (U := Input.base bits (fun _ ↦ 1) pm pq) (Z := Z) A ok pm pq ph room
    (sameTraining _ _ pm pq) correct hk se out base actor
    (scope.adequate bits _ pm pq (fun z _ ↦ Actor.originals_limit q X z))

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex (single bits pm pq) (Direct.schedule q) A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex (single bits pm pq) (Direct.schedule q) A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (scope : Usable (Direct.cuts q) hh A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :
    (UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Wide.Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)) ↔
      Tally.FiniteBalance q (Direct.records (q := q) A hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :=
  Direct.flex_main (U := Input.base bits (fun _ ↦ 1) pm pq) (Z := Z) A ok pm pq ph room
    (sameTraining _ _ pm pq) correct hk se base actor
    (scope.adequate bits _ pm pq (Actor.tagged_limit X))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
