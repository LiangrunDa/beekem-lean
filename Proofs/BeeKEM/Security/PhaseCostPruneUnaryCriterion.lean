module

public import Proofs.BeeKEM.Security.PhaseCostPruneUnarySecure
public import Proofs.BeeKEM.Security.PhaseCostPruneCriterion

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

noncomputable def residual (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) (c : Algorithm bits m q N) (d : Nat) : Residual.Amount :=
  Prune.remainder J hh A.K A.e A.S f X c.plan (A.T.draws m q h) (A.T.positive m q h)
    (trials m q c.groups c.width d)

variable (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (load : Timely D) (st : ∀ i d, RandomBits.SameTraining (U i d).plan J P h)

include ok pm pq ph pn room load st

theorem raw_close {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw U D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw U D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw U D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (i : ι) (d : Nat) :
    Residual.Close (Joint.perStage N (Residual.rawTotal m q h hh A.K A.e A.S (originals q X)))
      (residual A J hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) (U i d) d) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable := RandomBits.Original.learned (U := U) (D := D) (T := A.T) (S := A.S) (e := A.e)
    (h := h) (Z := Z) st
  have key := hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (stable.keys_stabilize A.S))
  have enc := se.full pq (A.fast ok) A.law (stable.ciphers_stabilize A.S)
  have pub := out.full pq (A.fast ok) A.law ok.bits (stable.outputs_stabilize A.S A.e)
  let c := U i d
  exact Prune.Meter.raw_close (hh := hh) (U := c.run) (D := D)
    (len := Atomic.length P bits) A.consistent ok.bits pm pq ph pn room (A.fast ok)
    A.law load c.few c.small c.fast base actor d
    (RandomBits.Original.at_entry A.independent
      (Average.Honest.core key) enc pub (i,d) (A.fast ok) A.law ok.bits pm pq)

theorem raw_criterion {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (raw U D A.T A.S A.e h Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (raw U D A.T A.S A.e h Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (raw U D A.T A.S A.e h Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (i : ι) (d : Nat) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ↔
      UniformSmall (magnitude (residual A J hh
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z) (U i d) d)) := by
  apply Joint.perStage_iff (a := Residual.rawTotal m q h hh A.K A.e A.S (originals q X))
    (fun z ↦ (J z).positive) pn
  exact raw_close (D := D) (U := U) A ok pm pq ph pn room load st
    hk se out base actor i d

theorem flex_close {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex U D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex U D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (i : ι) (d : Nat) :
    Residual.Close (Joint.perStage N (Residual.flexTotal hh A.K A.e A.S (Actor.tagged X) A.enc A.decode))
      (residual A J hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) (U i d) d) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have stable := RandomBits.Tagged.learned (U := U) (D := D) (T := A.T) (S := A.S) (e := A.e)
    (h := h) (Z := Z) (enc := A.enc) st
  have key := hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (stable.keys_stabilize A.S))
  have enc := se.full pq (A.fast ok) A.law (stable.ciphers_stabilize A.S)
  let c := U i d
  exact Prune.Meter.flex_close (hh := hh) (U := c.run) (D := D)
    (len := Atomic.length P bits) A.consistent ok.bits pm pq ph pn room (A.fast ok)
    A.law load c.few c.small c.fast A.parse base actor d
    (RandomBits.Tagged.at_entry A.independent A.uniformKey
      (Average.Honest.core key) enc (i,d) (A.fast ok) A.law ok.bits pm pq)

theorem flex_criterion {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flex U D A.T A.S A.e h Z A.enc))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flex U D A.T A.S A.e h Z A.enc)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (i : ι) (d : Nat) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ↔
      UniformSmall (magnitude (residual A J hh
        (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X) (U i d) d)) := by
  apply Joint.perStage_iff (a := Residual.flexTotal hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)
    (fun z ↦ (J z).positive) pn
  exact flex_close (D := D) (U := U) A ok pm pq ph pn room load st
    hk se base actor i d

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Unary
