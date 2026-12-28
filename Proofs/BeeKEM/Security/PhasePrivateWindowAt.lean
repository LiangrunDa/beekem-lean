module

public import Proofs.BeeKEM.Security.PhasePrivateWindowReduction
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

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
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Residual (magnitude)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

open Residual (Amount rawTotal flexTotal)
open Phase.Auto (BoundAt Estimate)
open Filtered.Direct (cuts)
open Randomize (avg)

open RandomBits (clipped)

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (i d : Nat)
include room pm pq ph

omit room pm pq ph
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_term (j : Nat) (b : Bool) (z k : Nat) :
    Randomize.rawTerm (rawTests (q := q) hh S i d A j) S.S b z k =
      Randomize.rawTerm (Private.Ideal.rawTests (q := q) hh S i d (A (clipped q z k)) j)
        S.S b z k := by
  unfold Randomize.rawTerm rawTests
  rfl

theorem raw_at
    (acc : Accuracy d (magnitude (Randomize.avg (count r) (fun j z k ↦
      Private.Ideal.loss (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k))))
    (small : ∀ b, UniformSmall (magnitude (Randomize.rawTerm
      (Randomize.raw (count r) (rawTests (q := q) hh S i d A)) S.S b))) :
    BoundAt (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k) (fun _ ↦ 1) d := by
  have pair := Private.Ideal.raw_estimate (r := r) (w := seeds S m q h i d)
    (N := fun _ ↦ 1) (B := Training.count m q i d) (S := S.S)
    (a := fun j z k ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q (A (clipped q z k)) j) z k)
    (u := fun j z k ↦
      Private.Ideal.risk (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (v := fun j z k ↦
      Private.Ideal.loss (q := q) hh S i d (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (BatchFit.positive bits m q (Training.count m q i d) (fun _ ↦ 1) d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (rawTests (q := q) hh S i d A)
    (fun j z k hk ↦ by
      have step := Private.Ideal.raw_fixed hh S room (A (clipped q z k)) i d j z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [← raw_term hh S A i d j false z k,← raw_term hh S A i d j true z k] at step
      exact step)
  exact pair.checked pq ph (Training.count_poly pm pq i d) acc small

omit room pm pq ph
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_term (j : Nat) (b : Bool) (z k : Nat) :
    Randomize.flexTerm (flexTests (q := q) hh S i d T j) S.S b z k =
      Randomize.flexTerm (Private.Ideal.flexTests (q := q) hh S i d (T (clipped q z k)) j)
        S.S b z k := by
  unfold Randomize.flexTerm flexTests
  rfl

theorem flex_at
    (acc : Accuracy d (magnitude (Randomize.avg (count r) (fun j z k ↦
      Private.Ideal.loss (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k))))
    (small : ∀ b, UniformSmall (magnitude (Randomize.flexTerm
      (Randomize.flex (count r) (flexTests (q := q) hh S i d T)) S.S b))) :
    BoundAt (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k) (fun _ ↦ 1) d := by
  have pair := Private.Ideal.flex_estimate (r := r) (w := seeds S m q h i d)
    (N := fun _ ↦ 1) (B := Training.count m q i d) (S := S.S)
    (a := fun j z k ↦ flexTotal hh S.K S.e S.S (flexPlayer (T (clipped q z k)) j) S.enc S.decode z k)
    (u := fun j z k ↦
      Private.Ideal.risk (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (v := fun j z k ↦
      Private.Ideal.loss (q := q) hh S i d (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (BatchFit.positive bits m q (Training.count m q i d) (fun _ ↦ 1) d (S.T.positive m q h)) (fun _ ↦ Nat.zero_lt_one)
    (flexTests (q := q) hh S i d T)
    (fun j z k hk ↦ by
      have step := Private.Ideal.flex_fixed hh S room (T (clipped q z k)) i d j z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [← flex_term hh S T i d j false z k,← flex_term hh S T i d j true z k] at step
      exact step)
  exact pair.checked pq ph (Training.count_poly pm pq i d) acc small

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
