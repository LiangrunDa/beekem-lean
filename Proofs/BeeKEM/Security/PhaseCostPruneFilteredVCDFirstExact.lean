module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First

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

open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q B h r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (A : Players P bits m q)

variable {w : Nat → Nat}

def high (r : Nat → Nat) (Y : Nat → Pairs bits m q w) (i d z k : Nat)
    (j : Fin (Private.count r z)) : Bool :=
  Meter.heavy (logs (Y j.val) z k) (q z) k (budget i z) (budget d z)

def Low (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ i, ∀ d, Risk.SmallCount q (high r Y i d)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh K e S f r A} {X : Drawers P m q h w}
    (src : HeldOut.Exact X S) (pw : ∀ z, 0 < w z)
    (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ t,
      Game.QueryBound (A k j.val z t) (q z+1))

include src

theorem computed (t : Nat → Nat) (z k j : Nat) :
    expected (Contact.draw (S z) (bits z) (m z) (q z) (h z))
      (Contact.reader hh K e f A z k j) (q z) k (t z) =
      mean (fun s : Meter.Key bits q w t z ↦
        ((Meter.score (q z) k
          (list (logs (diagonal hh K e f A X j) z k) s)).value : ℝ)) := by
  let φ := Prod.map (X z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q w z)))
      (Contact.draw (S z) (bits z) (m z) (q z) (h z)) :=
    ((src z).prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  exact Meter.score_mean law (Contact.reader hh K e f A z k j) (q z) k (t z)

include pw

theorem high_eq (i d : Nat) :
    high r (diagonal hh K e f A X) i d = exception hh K e S f r A i d := by
  funext z k j
  let φ := Prod.map (X z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q w z)))
      (Contact.draw (S z) (bits z) (m z) (q z) (h z)) :=
    ((src z).prod (MeasurePreserving.id _)).comp (finite_ticket _ _ _)
  exact (Meter.flag_eq law (width_pos bits q pw z) (Contact.reader hh K e f A z k j.val)
    (q z) k (budget i z) (budget d z)).symm

theorem low_iff : Low r (diagonal hh K e f A X) ↔ Bounded hh K e S f r A := by
  rw [← few_iff]
  simp only [Low,Few,high_eq (hh := hh) (K := K) (e := e) (f := f) (A := A) src pw]

include pm pq lim in
theorem low_rare : Low r (diagonal hh K e f A X) ↔ RareWindow hh K e S f r A :=
  (low_iff src pw).trans (first_iff pm pq lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
