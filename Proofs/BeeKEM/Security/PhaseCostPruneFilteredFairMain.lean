module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredDirect
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Fair

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Oracle
open FixedCoins (raw flex Algorithms)
open Sampling (Setup)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open Residual (magnitude)
open SingleChallenge
open Varying (height)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z}

open Filtered.Direct (schedule)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (power : PolyBound (fun z ↦ 2^(q z+1))) (correct : Negligible A.error)

include ok pm pq ph room power correct

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw (directory bits (fun _ ↦ 1) pm pq power) (schedule q) A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw (directory bits (fun _ ↦ 1) pm pq power) (schedule q) A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw (directory bits (fun _ ↦ 1) pm pq power) (schedule q) A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X) :
    (UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X))) ↔
      Tally.FiniteBalance q (Filtered.Direct.records (q := q) A hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) :=
  Direct.raw_main (U := Fair.base bits (fun _ ↦ 1) pm pq power) (Z := Z)
    A ok pm pq ph room (sameTraining bits (fun _ ↦ 1) pm pq power) correct
    hk se out base actor
    (adequate bits (fun _ ↦ 1) pm pq power (fun z _ ↦ Actor.originals_limit q X z))

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex (directory bits (fun _ ↦ 1) pm pq power) (schedule q) A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex (directory bits (fun _ ↦ 1) pm pq power) (schedule q) A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X) :
    (UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)) ↔
      Tally.FiniteBalance q (Filtered.Direct.records (q := q) A hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :=
  Direct.flex_main (U := Fair.base bits (fun _ ↦ 1) pm pq power) (Z := Z)
    A ok pm pq ph room (sameTraining bits (fun _ ↦ 1) pm pq power) correct
    hk se base actor
    (adequate bits (fun _ ↦ 1) pm pq power (Actor.tagged_limit X))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Fair
