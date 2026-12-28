module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTraining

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

variable {P : Nat → Suite} {bits m q w B W h : Nat → Nat}

abbrev Choices (m q B W : Nat → Nat) :=
  ∀ z, Nat → Plan (m z) (q z) (B z) (W z)

def logs (Y : Pairs bits m q w) (z k : Nat) : Fin (widthOf bits q w z) → Trace (m z) :=
  fun i ↦ Y z k i false

def fit (P : Nat → Suite) (h : Nat → Nat) (C : Choices m q B W) (Y : Pairs bits m q w)
    (pw : ∀ z, 0 < w z) (t : Nat → Nat) (i : Nat) :
    ByKey.Original P bits m q h (fun _ ↦ 1) B :=
  fun z k _ ↦
    let a := cap (q z+1) k
    train (C z a) a (logs Y z a) (P z) (h z) (width_pos bits q pw z) (t z) i

theorem stable (C : Choices m q B W) (Y : Pairs bits m q w) (pw : ∀ z, 0 < w z)
    (t : Nat → Nat) (i z k : Nat) :
    fit P h C Y pw t i z k = fit P h C Y pw t i z (cap (q z+1) k) := by
  funext u
  simp only [fit,Cap.idempotent]

def Trains (C : Choices m q B W) (Y : Pairs bits m q w) (E : Flags bits q w) (d : Nat) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Works (C z k) k (logs Y z k) (E z k) (trials m q B W d z)

theorem reads (J : Cuts q (fun _ ↦ 1)) (C : Choices m q B W) (Y : Pairs bits m q w)
    (pw : ∀ z, 0 < w z) (t : Nat → Nat) (A : Derived.Actors P bits m q) (i : Nat) :
    ByKey.Reads J (ByKey.lift (fit P h C Y pw t i)) A :=
  ByKey.reads_all J _ A fun _ _ _ _ ↦ rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q (fun _ ↦ 1)) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w) (C : Choices m q B W)
    (pw : ∀ z, 0 < w z)

noncomputable def loss (d : Nat) : Amount :=
  Randomize.avg (rolls bits m q w B W d) (fun i ↦ Audit.averageLoss J
    (ByKey.lift (fit P h C (runs hh K e f A X) pw (trials m q B W d) i))
      hh K e S f A (fun _ _ _ ↦ true))

theorem nonneg (d z k : Nat) : 0 ≤ loss J hh K e S f A X C pw d z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Audit.averageLoss_nonneg J _ hh K e S f A _ z k) (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh K e S f A X C} {E : Flags bits q w} {d : Nat}
    (lim : ∀ z u, Game.QueryBound (A z u) (q z+1))
    (src : HeldOut.Exact X S)

include lim src

theorem Trains.bound (ok : Trains C (runs hh K e f A X) E d) (z k : Nat) (hk : 1 ≤ k) :
    loss J hh K e S f A X C pw d z k ≤
      trials m q B W d z * Tally.portion (E z (cap (q z+1) k)) +
        1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ) := by
  let a := cap (q z+1) k
  let Y := logs (runs hh K e f A X) z a
  have prep := ok z a (cap_pos _ hk) (cap_le _ _)
  refine le_trans ?_ (prep.bound (width_pos bits q pw z) (scale_pos d z) (z+1))
  apply Common.Sample.mean_le
  intro s
  refine (Common.Sample.mean_le (g := fun _ ↦ risk (C z a) a Y s) ?_).trans
    (mean_const ((J z).nonempty (bits z)) _).le
  intro u
  exact test_le k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z)
    (lim z) (J z) u (C z a) (src z) (width_pos bits q pw z) s

theorem Trains.accuracy (ok : Trains C (runs hh K e f A X) E d)
    (pm : PolyBound m) (pq : PolyBound q) (pB : PolyBound B) (pW : PolyBound W)
    (rare : Risk.SmallCount q E) :
    Accuracy d (magnitude (loss J hh K e S f A X C pw d)) := by
  have small := (Risk.count_iff E (Ordinary.positive bits q pw)).mpr rare
  have fee := (small.mul_poly (trials_poly pm pq pB pW d)).accuracy (d+2)
  refine ((fee.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k hk
  rw [magnitude,abs_of_nonneg (nonneg J hh K e S f A X C pw d z k)]
  refine (ENNReal.ofReal_le_ofReal (ok.bound J pw lim src z k hk)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rw [magnitude,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_abs_self _) (Nat.cast_nonneg _))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
