module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredMain
public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredObserved

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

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
    {J : Cuts q N} {D : Schedules J} {hh : ∀ z, 0 < h z}
    {U : Algorithms ι bits m q N} {V : Attention P m q h N}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (load : Timely D) (st : ∀ i d, RandomBits.SameTraining (Filtered.Meter.wrap pm pq U i d).plan J P h)

variable (correct : Negligible A.error) (short : ∀ z, Tiny (J z))

include ok pm pq ph pn room load st correct short

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw (Filtered.Meter.wrap pm pq U) D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw (Filtered.Meter.wrap pm pq U) D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw (Filtered.Meter.wrap pm pq U) D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (scope : Adequate U J hh A.K A.e A.S
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z))
    (observed : Observed J (fun z _ ↦ originals q X z) V) :
    (UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X))) ↔
      UniformSmall (magnitude (balance J hh A.K A.e A.S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) V)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  rw [← outsideScore_eq J hh A.K A.e A.S _ _ V short (Observed.listens _ _ _ observed)]
  exact Filtered.raw_main (D := D) (Z := Z) A ok pm pq ph pn room load st correct
    hk se out base actor scope

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex (Filtered.Meter.wrap pm pq U) D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex (Filtered.Meter.wrap pm pq U) D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (scope : Adequate U J hh A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X))
    (observed : Observed J (Actor.tagged X) V) :
    (UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)) ↔
      UniformSmall (magnitude (balance J hh A.K A.e A.S
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) V)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  rw [← outsideScore_eq J hh A.K A.e A.S _ _ V short (Observed.listens _ _ _ observed)]
  exact Filtered.flex_main (D := D) (Z := Z) A ok pm pq ph pn room load st correct
    hk se base actor scope

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
