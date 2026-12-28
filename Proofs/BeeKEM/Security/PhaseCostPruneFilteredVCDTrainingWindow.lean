module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingMean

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

open Randomize (avg)

variable {bits m q w r B : Nat → Nat} {Y : Nat → Pairs bits m q w}

variable {P : Nat → Suite} {W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Nat → Nat → Derived.Actors P bits m q} {X : Drawers P m q h w}
    (J : Cuts q (fun _ ↦ 1)) (lim : ∀ a j z u, Game.QueryBound (A a j z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X S)
    (pm : PolyBound m) (pq : PolyBound q)

include lim src

theorem window_bound {C : Choices m q B W} {E : Flags bits q w} {d : Nat} (j : Nat)
    (ok : Trains C (fun z k ↦ runs hh K e f (A k j) X z k) E d) (z k : Nat) (hk : 1 ≤ k) :
    loss J hh K e S f (A (cap (q z+1) k) j) X C pw d z k ≤
      trials m q B W d z * Tally.portion (E z (cap (q z+1) k)) +
        1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ) := by
  let a := cap (q z+1) k
  let Y := logs (runs hh K e f (A a j) X) z a
  have prep := ok z a (cap_pos _ hk) (cap_le _ _)
  refine le_trans ?_ (prep.bound (width_pos bits q pw z) (scale_pos d z) (z+1))
  apply Common.Sample.mean_le
  intro s
  refine (Common.Sample.mean_le (g := fun _ ↦ risk (C z a) a Y s) ?_).trans
    (mean_const ((J z).nonempty (bits z)) _).le
  intro u
  exact test_le k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A a j z)
    (lim a j z) (J z) u (C z a) (src z) (width_pos bits q pw z) s

include lim src pm pq

theorem window_accuracy {C : Choices m q B W} {E : Nat → Flags bits q w} {d : Nat}
    (done : ∀ j, Trains C (fun z k ↦ runs hh K e f (A k j) X z k) (E j) d)
    (pB : PolyBound B) (pW : PolyBound W)
    (rare : UniformSmall (magnitude (avg (Private.count r) (penalty E)))) :
    Accuracy d (magnitude (avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X C pw d z k))) := by
  have fee := (rare.mul_poly (trials_poly pm pq pB pW d)).accuracy (d+2)
  refine ((fee.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k hk
  have nn : 0 ≤ avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X C pw d z k) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
      (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg nn]
  have mean_le := Common.Sample.mean_le (fun j : Fin (Private.count r z) ↦
    window_bound J lim pw src j.val (done j.val) z k hk)
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Private.positive r z),
    mean_const (Private.positive r z),mean_scale] at mean_le
  refine (ENNReal.ofReal_le_ofReal mean_le).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rw [magnitude,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_abs_self _) (Nat.cast_nonneg _))

theorem Mixed.window (ok : Mixed r m q (fun j z k ↦ runs hh K e f (A k j) X z k)) :
    ∃ i, ∀ d, Accuracy d (magnitude (avg (Private.count r) (fun j z k ↦
      loss J hh K e S f (A (cap (q z+1) k) j) X (plans m q i d) pw d z k))) := by
  obtain ⟨i,E,rare,trained⟩ := ok.train
  exact ⟨i,fun d ↦ window_accuracy J lim pw src pm pq (fun j ↦ trained j d)
    (count_poly pm pq i d) (PolyBound.const 1) ((marked_iff r pw E).mp rare)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
