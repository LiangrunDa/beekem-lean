module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingPermit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter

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

open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (TraceCode TapeCode Primitive every_valid)
open Lottery (RawPolicy FlexPolicy Short)
open Cost (Tick ViewBound)
open BatchFit.Meter (Codes Fast)
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

open Oracle
open Randomize.Meter (Mode RawPermit FlexPermit RawCert FlexCert)
open Ordinary (table)
open Randomize.Meter (rawGames flexGames raw_accepts flex_accepts)
open Grouped.Meter (whole_timely)
open Residual (rawTotal flexTotal)
open Phase.Auto (BoundAt)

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

variable {i d : Nat} {len : ∀ z, (P z).SK → Nat}
    {E : Flags bits q (A.T.width m q h)}

include ok pm pq ph room

theorem raw_at {Z : RawPolicy P bits m σ} {X : Actor.Original P bits m σ}
    (G : Randomize.Meter.RawGames h (Raw q h A Z i d) Z true A.S len A.e)
    (base : Z.base A.e A.fill A.pad) (actor : RawPolicy.Allowed Z q X)
    (done : Trains (plans m q i d)
      (table A hh (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) E d)
    (rare : Risk.SmallCount q E) :
    BoundAt (rawTotal m q h hh A.K A.e A.S (originals q X)) (fun _ ↦ 1) d := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have tape := A.fast ok
  have pB := count_poly pm pq i d
  have pt := trials_poly pm pq pB (PolyBound.const 1) d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (tape.short pm pq ph)) pt
  let pw := A.T.positive m q h
  let V := plainTrace A hh room X
  have cheap : V.price := by
    obtain ⟨u,pu,fee⟩ := actor.2
    exact simulate_fast _ _ _ _ _ _ _ _ _ ok.bits pm pq ph (tape.program pm pq ph)
      ⟨u,pu,Lottery.Audit.original_price fee⟩
  have timed := raw_fast P h (codes bits m q i d) V pw _ pm pq pt pB
    (PolyBound.const 1).clog_two (Training.fast bits pm pq i d) cheap
  have allow := Raw.build (A := A) (Z := Z) (i := i) (d := d) hh room X ok base actor
  have permitted := raw_accepts (hh := hh) ok.bits pm pq ph (PolyBound.const 1).clog_two pB
    short G base actor allow (whole_timely q) timed (mode_fast _ _ _)
  let U := fit P h (plans m q i d)
    (table A hh (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q X z)) pw (steps m q i d)
  have lim := Actor.originals_limit q X
  have acc := done.accuracy (Direct.cuts q) pw (fun z _ ↦ lim z)
    (A.law.exact m q h A.independent) pm pq pB (PolyBound.const 1) rare
  exact Randomize.raw_at (Direct.cuts q) (fun _ _ _ _ ↦ true) A.fill A.pad
    A.consistent pm pq ph room (BatchFit.positive bits m q _ _ d pw) pB U lim
    (reads _ _ _ _ _ _) (rawGames G) (Or.inr ⟨acc,permitted⟩)

theorem flex_at {Z : FlexPolicy P bits m q σ} {X : DerivedCode P bits m q σ}
    (G : Randomize.Meter.FlexGames h (Flex q h A Z i d) Z true A.S len A.e A.enc)
    (base : Z.base A.enc A.fill A.pad) (actor : FlexPolicy.Allowed Z X)
    (done : Trains (plans m q i d)
      (table A hh (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) E d)
    (rare : Risk.SmallCount q E) :
    BoundAt (flexTotal hh A.K A.e A.S (Actor.tagged X) A.enc A.decode) (fun _ ↦ 1) d := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (A.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (A.key z).injective.countable
  have tape := A.fast ok
  have pB := count_poly pm pq i d
  have pt := trials_poly pm pq pB (PolyBound.const 1) d
  have short := Learning.Meter.short_size
    (Learning.Meter.width_short ok.bits pq (tape.short pm pq ph)) pt
  let pw := A.T.positive m q h
  let V := derivedTrace A hh room X
  have cheap : V.price := simulate_fast _ _ _ _ _ _ _ _ _ ok.bits pm pq ph
    (tape.program pm pq ph) actor.2
  have timed := flex_fast P h (codes bits m q i d) V pw _ pm pq pt pB
    (PolyBound.const 1).clog_two (Training.fast bits pm pq i d) cheap
  have allow := Flex.build (A := A) (Z := Z) (i := i) (d := d) hh room X ok base actor
  have permitted := flex_accepts (hh := hh) ok.bits pm pq ph (PolyBound.const 1).clog_two pB
    short G base actor allow (whole_timely q) timed (mode_fast _ _ _)
  let U := fit P h (plans m q i d)
    (table A hh (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged X)) pw (steps m q i d)
  have lim := Actor.tagged_limit X
  have acc := done.accuracy (Direct.cuts q) pw lim
    (A.law.exact m q h A.independent) pm pq pB (PolyBound.const 1) rare
  exact Randomize.flex_at (Direct.cuts q) (fun _ _ _ _ ↦ true) A.fill A.pad
    A.consistent pm pq ph room (BatchFit.positive bits m q _ _ d pw) pB
    (fun j ↦ ByKey.lift (U j)) A.parse lim (reads _ _ _ _ _ _) (flexGames G)
    (Or.inr ⟨acc,permitted⟩)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
