module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdealMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (table)
open Lottery (RawPolicy FlexPolicy)
open Sampling (Setup)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)
open ByKey.Meter (RawGames FlexGames rawGames flexGames)
open Grouped.Meter (whole_timely)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h B : Nat → Nat}
    {hh : ∀ z, 0 < h z}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P bits) (ok : A.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pB : PolyBound B)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (correct : Negligible A.honestError) (pos : ∀ z, 0 < B z)
    {len : ∀ z, (P z).SK → Nat}

include ok pm pq ph pB room correct

theorem raw_main {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (G : RawGames h (Original P bits m q h B pos) Z true A.S len A.e)
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (test : Paint m q B (table A hh
      (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z))) :
    UniformSmall (Wide.advantage m q h hh A.K A.e A.S (originals q X)) ∧
      Wide.Reliable m q h hh A.K A.e A.S (originals q X) ∧
      UniformSmall (Wide.Growth.rawExcess m q h hh A.K A.e A.S (originals q X)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have limit := Actor.originals_limit q X
  obtain ⟨a,low⟩ := test.low (Direct.cuts q) (fun z _ ↦ limit z)
    (A.law.exact m q h A.independent) (A.T.positive m q h) pos
  let U := build P bits h pos a
  have fit := ByKey.Meter.raw_accepts (hh := hh) ok.bits pm pq ph (PolyBound.const 1).clog_two
    pB G base actor (Original.run (pos := pos) a (space_poly pm pq pB))
    (whole_timely q) (fast P bits h a pos pm pq pB)
  have bound := ByKey.raw_estimate (hh := hh) (e := A.e) (Direct.cuts q) A.fill A.pad
    A.consistent room A.independent U limit (reads _ pos a _)
  have ki := bound.low pq ph pB (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1) low
    (fun b ↦ ByKey.raw_small _ A.consistent pm pq ph U (rawGames G) b
      ⟨fit.keys b,fit.cipher b,fit.root b⟩)
  have rel := A.raw_reliable hh pm pq ph (fun z ↦ (room z).le) correct limit
  exact ⟨ki,rel,Wide.Growth.raw_score ⟨ki,rel⟩⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (G : FlexGames h (Tagged P bits m q h B pos) Z true A.S len A.e A.enc)
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (test : Paint m q B (table A hh
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X))) :
    UniformSmall (Derived.advantage m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) ∧
      Derived.Reliable m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode ∧
      UniformSmall (Wide.Growth.flexExcess m q h hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have limit := Actor.tagged_limit X
  obtain ⟨a,low⟩ := test.low (Direct.cuts q) limit
    (A.law.exact m q h A.independent) (A.T.positive m q h) pos
  let U := ByKey.lift (build P bits h pos a)
  have fit := ByKey.Meter.flex_accepts (hh := hh) ok.bits pm pq ph (PolyBound.const 1).clog_two
    pB G base actor (Tagged.run (pos := pos) a (space_poly pm pq pB))
    (whole_timely q) (lifted_fast P bits h a pos pm pq pB)
  have bound := ByKey.flex_estimate (hh := hh) (e := A.e) (Direct.cuts q) A.fill A.pad
    A.consistent room A.independent U A.parse A.uniformKey limit (reads _ pos a _)
  have ki := bound.low pq ph pB (fun _ ↦ Nat.zero_lt_one) (PolyBound.const 1) low
    (fun b ↦ ByKey.flex_small _ A.consistent pm pq ph U (flexGames G) b
      ⟨fit.keys b,fit.cipher b⟩)
  have rel := A.flex_reliable hh pm pq ph (fun z ↦ (room z).le) correct limit
  exact ⟨ki,rel,Wide.Growth.flex_score ⟨ki,rel⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ideal
