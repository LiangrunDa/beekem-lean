module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Oracle
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Lottery (RawPolicy FlexPolicy)
open Residual (rawTotal flexTotal)
open Phase.Auto (BoundAt)
open Ordinary (table)

def Scope {bits w : Nat → Nat} (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ B, PolyBound B ∧ Ideal.Width m q B Y

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (A : Sampling.Setup P bits)
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (ok : A.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)

variable (correct : Negligible A.error)

include ok pm pq ph room correct

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (Meter.original q h A Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (Meter.original q h A Z)))
    (out : RandomBits.Unary.Root A.S A.T q A.e
      (RandomBits.Original.publicClass A.T (Meter.original q h A Z)))
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (test : Scope m q (table A hh
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z))) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Growth.rawExcess m q h hh A.K A.e A.S (originals q X)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have st := Meter.raw_directory q h A Z
  have key := hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (st.keys_stabilize A.S))
  have enc := se.full pq (A.fast ok) A.law (st.ciphers_stabilize A.S)
  have pub := out.full pq (A.fast ok) A.law ok.bits (st.outputs_stabilize A.S A.e)
  obtain ⟨B,pB,width⟩ := test
  obtain ⟨i,E,rare,done⟩ := trainable pB width
  have ki := BoundAt.small (a := rawTotal m q h hh A.K A.e A.S (originals q X))
    (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1) (fun d ↦
      Meter.raw_at A ok pm pq ph room
        (RandomBits.Original.at_entry A.independent (Average.Honest.core key)
          enc pub (i,d) (A.fast ok) A.law ok.bits pm pq)
        base actor (done d) rare)
  have small := A.from_hkr ok pq hk correct
  have rel := A.raw_reliable hh pm pq ph (fun z ↦ (room z).le) small (Actor.originals_limit q X)
  exact ⟨ki,rel,Growth.raw_score ⟨ki,rel⟩⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (Meter.tagged q h A Z))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (Meter.tagged q h A Z)))
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (test : Scope m q (table A hh
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X))) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have st := Meter.flex_directory q h A Z
  have key := hk.full pq (A.fast ok) A.law (RandomBits.Unary.add_checker (st.keys_stabilize A.S))
  have enc := se.full pq (A.fast ok) A.law (st.ciphers_stabilize A.S)
  obtain ⟨B,pB,width⟩ := test
  obtain ⟨i,E,rare,done⟩ := trainable pB width
  have ki := BoundAt.small (a := flexTotal hh A.K A.e A.S (Actor.tagged X) A.enc A.decode)
    (N := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1) (fun d ↦
      Meter.flex_at A ok pm pq ph room
        (RandomBits.Tagged.at_entry A.independent A.uniformKey (Average.Honest.core key)
          enc (i,d) (A.fast ok) A.law ok.bits pm pq)
        base actor (done d) rare)
  have small := A.from_hkr ok pq hk correct
  have rel := A.flex_reliable hh pm pq ph (fun z ↦ (room z).le) small (Actor.tagged_limit X)
  exact ⟨ki,rel,Growth.flex_score ⟨ki,rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
