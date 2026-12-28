module

public import Proofs.BeeKEM.Security.PhasePrivateIdealFixed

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

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (i d : Nat)
include room pm pq ph

theorem raw_at
    (acc : Accuracy d (magnitude (Randomize.avg (count r) (fun j ↦
      loss (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z)))))
    (small : ∀ b, UniformSmall (magnitude (Randomize.rawTerm
      (Randomize.raw (count r) (rawTests (q := q) hh S i d A)) S.S b))) :
    BoundAt (totalRaw m q h hh S A) (fun _ ↦ 1) d := by
  have pair := raw_estimate (r := r) (w := seeds S m q h i d)
    (a := fun j ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q A j))
    (u := fun j ↦ risk (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z))
    (v := fun j ↦ loss (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun z _ ↦ rawPlayer q A j z))
    (BatchFit.positive bits m q _ _ d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (rawTests (q := q) hh S i d A) (raw_fixed hh S room A i d)
  exact pair.checked pq ph (Training.count_poly pm pq i d) acc small

theorem flex_at
    (acc : Accuracy d (magnitude (Randomize.avg (count r) (fun j ↦
      loss (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j)))))
    (small : ∀ b, UniformSmall (magnitude (Randomize.flexTerm
      (Randomize.flex (count r) (flexTests (q := q) hh S i d T)) S.S b))) :
    BoundAt (totalFlex hh S T) (fun _ ↦ 1) d := by
  have pair := flex_estimate (r := r) (w := seeds S m q h i d)
    (a := fun j ↦ flexTotal hh S.K S.e S.S (flexPlayer T j) S.enc S.decode)
    (u := fun j ↦ risk (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j))
    (v := fun j ↦ loss (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j))
    (BatchFit.positive bits m q _ _ d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (flexTests (q := q) hh S i d T) (flex_fixed hh S room T i d)
  exact pair.checked pq ph (Training.count_poly pm pq i d) acc small

end Proofs.BeeKEM.Security.Live.Phase.Private.Ideal
