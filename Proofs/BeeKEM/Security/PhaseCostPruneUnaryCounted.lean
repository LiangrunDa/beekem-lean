module

public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryCriterion
public import Proofs.BeeKEM.Security.PhaseLearningPruneTallyFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Unary

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Lottery (RawPolicy FlexPolicy)
open Oracle
open FixedCoins (raw flex Algorithms Algorithm Adequate)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open Residual (magnitude)
open SingleChallenge
open Varying (height)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {σ : Nat → Type} {ι : Type*} {bits m q h N : Nat → Nat}
    {J : Cuts q N} {D : Schedules J} {hh : ∀ z, 0 < h z}
    {U : Algorithms ι bits m q N}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits)

def records (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) (c : Algorithm bits m q N) (d : Nat) :=
  Tally.poll J hh A.K A.e f X c.plan (A.T.draws m q h) (A.T.positive m q h)
    (trials m q c.groups c.width d)

theorem finite_iff
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) (c : Algorithm bits m q N) (d : Nat)
    (lim : ∀ z a, Game.QueryBound (X z a) (q z+1))
    (stable : RandomBits.SameTraining c.plan J P h) :
    UniformSmall (magnitude (residual A J hh f X c d)) ↔
      Tally.FiniteBalance q (records A J hh f X c d) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  exact Tally.finite_remainder_iff c.plan (A.T.positive m q h) (trials m q c.groups c.width d)
    lim (A.law.exact m q h A.independent) stable

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (load : Timely D) (st : ∀ i d, RandomBits.SameTraining (U i d).plan J P h)

include ok pm pq ph pn room load st

theorem raw_counted {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw U D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw U D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw U D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (i : ι) (d : Nat) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ↔
      Tally.FiniteBalance q (records A J hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) (U i d) d) := by
  refine (raw_criterion (D := D) (U := U) (Z := Z) A ok pm pq ph pn room load st hk se out
    base actor i d).trans ?_
  exact finite_iff A _ _ (U i d) d (fun z _ ↦ Actor.originals_limit q X z) (st i d)

theorem flex_counted {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex U D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex U D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (i : ι) (d : Nat) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ↔
      Tally.FiniteBalance q (records A J hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) (U i d) d) := by
  refine (flex_criterion (D := D) (U := U) (Z := Z) A ok pm pq ph pn room load st hk se
    base actor i d).trans ?_
  exact finite_iff A _ _ (U i d) d (Actor.tagged_limit X) (st i d)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Unary
