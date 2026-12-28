module

public import Proofs.BeeKEM.Security.PhaseLearningPruneRisk
public import Proofs.BeeKEM.Security.PhaseLearningManyFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h N w p t B W : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

open HeldOut (Exact)

open Wide.Select.Lottery.Retry (mean_const)

def fit (P : Nat → Suite) (h : Nat → Nat) (C : Plans bits m q N B W)
    (Y : Joint.Records bits m q N w) (pw : ∀ z, 0 < w z) (t : Nat → Nat) (i : Nat) :
    ByKey.Original P bits m q h N B := fun z k d ↦ train k (C z k d) (Y z k d) (pw z) (t z) i

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

noncomputable def loss (pw : ∀ z, 0 < w z) (t : Nat → Nat) : Amount :=
  Randomize.avg (size (widthOf bits q w) t) fun i ↦
    Joint.averageRisk J (ByKey.lift (fit P h C (Joint.records J hh K e f A X)
      (width_pos bits q pw) t i)) hh K e S f A

theorem loss_nonneg (pw : ∀ z, 0 < w z) (t : Nat → Nat) (z k : Nat) :
    0 ≤ loss J hh K e S f A C X pw t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

def Attains (d : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, AtSize k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (S z) (C z k u)
      (trials m q B W d z) (b u)) ∧ mean b ≤ err z k

variable {J hh K e S f A C X} {err : Amount} {d : Nat}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (pw : ∀ z, 0 < w z)
    (src : Exact X S)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim pw src

theorem Attains.bound (ok : Attains J hh K e S f A C d err)
    (z k : Nat) (hk : 1 ≤ k) :
    let t := trials m q B W d
    loss J hh K e S f A C X pw t z k ≤ t z * err z k + 1 / (2:ℝ)^(z+1) +
      1 / (scale d z : ℝ) := by
  obtain ⟨b,each,le⟩ := ok z k hk
  dsimp only
  unfold loss Randomize.avg Joint.averageRisk
  rw [mean_switch]
  refine (Common.Sample.mean_le (g := fun u ↦
    (trials m q B W d z : ℝ) * b u + 1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ)) ?_).trans ?_
  · intro u
    have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (src z) (fun i ↦ stage_limit k (J z) u (lim z i))
    exact (each u).bound (Y := Joint.records J hh K e f A X z k u)
      (width_pos bits q pw z) (scale_pos d z) eq (z+1)
  · rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const ((J z).nonempty (bits z)),
      mean_const ((J z).nonempty (bits z)),mean_scale]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) le_rfl) le_rfl

theorem Attains.accuracy (ok : Attains J hh K e S f A C d err)
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude err)) :
    Accuracy d (magnitude (loss J hh K e S f A C X pw (trials m q B W d))) := by
  have small := rare.mul_poly (trials_poly pm pq pb pwf d)
  refine (((small.add tail).accuracy _).add (inverse d)).mono ?_
  intro z k hk
  rw [magnitude,magnitude,abs_of_nonneg (loss_nonneg J hh K e S f A C X pw _ z k),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (ok.bound lim pw src z k hk)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))) le_rfl)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
