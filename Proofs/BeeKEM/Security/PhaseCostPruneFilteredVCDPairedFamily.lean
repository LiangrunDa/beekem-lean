module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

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

variable {P : Nat → Suite} {bits m q w h r : Nat → Nat}

abbrev Index (bits m q w : Nat → Nat) (i d z : Nat) :=
  Fin (widthOf bits q w z ^ length m q i d z)

def report (Y : Pairs bits m q w) (i d z k : Nat) (s : Index bits m q w i d z) :=
  fail (q z) k (budget i z) (list (Y z k) s)

noncomputable def price (Y : Pairs bits m q w) (i d : Nat) : Amount :=
  Cap.amount q fun z k ↦ Tally.portion (report Y i d z k)

def directory (bits m q : Nat → Nat) (i d : Nat) :
    Plans bits m q (fun _ ↦ 1) (Training.count m q i d) (fun _ ↦ 1) :=
  fun z k _ ↦ choice m q i d z k

theorem base_eq (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    (Input.base bits (fun _ ↦ 1) pm pq i d).plan = directory bits m q i d := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Drawers P m q h w}
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (J : Cuts q (fun _ ↦ 1)) (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X S)

include src

theorem estimate {A : Derived.Actors P bits m q} (lim : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (i d z k : Nat) :
    |Prune.remainder J hh K e S f A (Filtered.plans (directory bits m q i d)) X pw
      (length m q i d) z k - outsideScore J hh K e S f A z k| ≤
    price (runs hh K e f A X) i d z k + 1 / (2:ℝ)^(z+1) + 1 / (scale d z:ℝ) := by
  let a := cap (q z+1) k
  let E := report (runs hh K e f A X) i d z a
  let c := price (runs hh K e f A X) i d z k + 1 / (2:ℝ)^(z+1) + 1 / (scale d z:ℝ)
  let G := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  unfold Prune.remainder Randomize.avg Joint.averageBalance outsideScore
  rw [mean_switch,mean_subtract]
  refine (mean_abs_le (b := fun _ ↦ c) ?_).trans (mean_const ((J z).nonempty (bits z)) c).le
  intro u
  have eq := Joint.joint_law k G (f z) (fun x ↦ stage (J z) k u (A z x))
    (src z) (fun x ↦ stage_limit k (J z) u (lim z x))
  refine le_trans (abs_mean (pow_pos (width_pos bits q pw z) _) _ _) ?_
  refine sample_bound (choice m q i d z k) (width_pos bits q pw z) (scale_pos d z)
    eq (z+1) E ?_
  intro s ok
  exact staged G (f z) (A z) (lim z) (J z) u k (list (sample (X z)) s) ok

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
