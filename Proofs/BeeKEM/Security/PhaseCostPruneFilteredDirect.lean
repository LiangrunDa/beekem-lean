module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredMain
public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Direct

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

variable {P : Nat → Suite} {σ : Nat → Type} {ι : Type*} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {U : Algorithms ι bits m q (fun _ ↦ 1)}

def cuts (q : Nat → Nat) : Cuts q (fun _ ↦ 1) := fun z ↦ Partition.whole (q z+1)

def schedule (q : Nat → Nat) : Schedules (cuts q) := fun z ↦ Phase.Meter.whole (q z+1)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

def records (hh : ∀ z, 0 < h z)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) :=
  direct hh A.K A.e f X (A.T.draws m q h)

theorem iff_count
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) (lim : ∀ z a, Game.QueryBound (X z a) (q z+1)) :
    UniformSmall (magnitude (outsideScore (cuts q) hh A.K A.e A.S f X)) ↔
      Tally.FiniteBalance q (records (q := q) A hh f X) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  rw [Filtered.whole _ _ _ _ _ _ lim]
  exact direct_iff lim (A.law.exact m q h A.independent) (A.T.positive m q h)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (st : ∀ i d, RandomBits.SameTraining (Filtered.Meter.wrap pm pq U i d).plan (cuts q) P h)
    (correct : Negligible A.error)

include ok pm pq ph room st correct

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw (Filtered.Meter.wrap pm pq U) (schedule q) A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw (Filtered.Meter.wrap pm pq U) (schedule q) A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw (Filtered.Meter.wrap pm pq U) (schedule q) A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (scope : Adequate U (cuts q) hh A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) :
    (UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X))) ↔
      Tally.FiniteBalance q (records (q := q) A hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) :=
  (Filtered.raw_main (U := U) (D := schedule q) (Z := Z) A ok pm pq ph
    (PolyBound.const 1) room (Grouped.Meter.whole_timely q) st correct
    hk se out base actor scope).trans
      (iff_count A _ _ (fun z _ ↦ Actor.originals_limit q X z))

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex (Filtered.Meter.wrap pm pq U) (schedule q) A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex (Filtered.Meter.wrap pm pq U) (schedule q) A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (scope : Adequate U (cuts q) hh A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :
    (UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)) ↔
      Tally.FiniteBalance q (records (q := q) A hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) :=
  (Filtered.flex_main (U := U) (D := schedule q) (Z := Z) A ok pm pq ph
    (PolyBound.const 1) room (Grouped.Meter.whole_timely q) st correct
    hk se base actor scope).trans
      (iff_count A _ _ (Actor.tagged_limit X))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Direct
