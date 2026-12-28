module

public import Proofs.BeeKEM.Security.PhasePrivateIdealAverage
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingMean
public import Proofs.BeeKEM.Security.PhasePrivateSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Ideal

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (magnitude)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Residual (Amount rawTotal flexTotal)
open Phase.Auto (BoundAt Estimate)
open Filtered.Direct (cuts)
open Randomize (avg)

variable (i d : Nat)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q)

noncomputable def risk : Amount :=
  Randomize.avg (seeds S m q h i d) (fun s ↦ ByKey.averageError (cuts q)
    (ByKey.lift (plan hh S i d f X s)) hh S.K S.e S.S f X)

noncomputable def loss : Amount :=
  Training.loss (cuts q) hh S.K S.e S.S f X (S.T.draws m q h)
    (Training.plans m q i d) (S.T.positive m q h) d

include room

theorem raw_fixed (j : Nat) :
    Estimate (fun _ ↦ 1) q h (Training.count m q i d)
      (rawTotal m q h hh S.K S.e S.S (rawPlayer q A j))
      (Randomize.rawTerm (rawTests (q := q) hh S i d A j) S.S)
      (risk (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z))
      (loss (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let U := plan (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z)
  have lim := Actor.originals_limit q (fix A j)
  exact Randomize.raw_estimate (w := seeds S m q h i d)
    (fun s ↦ ByKey.Audit.rawTests (cuts q) (fun _ _ _ ↦ true)
      (U s) hh S.e S.fill S.pad (rawPlayer q A j))
    (BatchFit.positive bits m q _ _ d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (fun s ↦ ByKey.Audit.raw_estimate (hh := hh) (cuts q) (fun _ _ _ ↦ true)
      S.fill S.pad S.consistent room S.independent (U s)
      lim (Training.reads _ _ _ _ _ _ _))

theorem flex_fixed (j : Nat) :
    Estimate (fun _ ↦ 1) q h (Training.count m q i d)
      (flexTotal hh S.K S.e S.S (flexPlayer T j) S.enc S.decode)
      (Randomize.flexTerm (flexTests (q := q) hh S i d T j) S.S)
      (risk hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j))
      (loss hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let U := plan hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j)
  have lim := Actor.tagged_limit (fix T j)
  exact Randomize.flex_estimate (w := seeds S m q h i d)
    (fun s ↦ ByKey.Audit.flexTests (cuts q) (fun _ _ _ ↦ true)
      (ByKey.lift (U s)) hh S.e S.enc S.fill S.pad (flexPlayer T j))
    (BatchFit.positive bits m q _ _ d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (fun s ↦ ByKey.Audit.flex_estimate (hh := hh) (cuts q) (fun _ _ _ ↦ true)
      S.fill S.pad S.consistent room S.independent (ByKey.lift (U s)) S.parse S.uniformKey
      lim (Training.reads _ _ _ _ _ _ _))

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
