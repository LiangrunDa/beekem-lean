module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered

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

theorem mean_subtract {u : Nat} (a b : Fin u → ℝ) :
    mean a - mean b = mean (fun i ↦ a i - b i) := by
  simp only [mean,Finset.sum_sub_distrib,sub_div]

theorem abs_mean {u : Nat} (hu : 0 < u) (a : Fin u → ℝ) (b : ℝ) :
    |mean a - b| ≤ mean (fun i ↦ |a i - b|) := by
  have eq : mean a - b = mean (fun i ↦ a i - b) :=
    (congrArg (mean a - ·) (mean_const hu b).symm).trans (mean_subtract _ _)
  rw [eq]
  exact mean_abs_le (fun _ ↦ le_rfl)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

noncomputable def outsideScore : Amount := fun z k ↦
  mean fun u ↦ outside k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun i ↦ stage (J z) k u (A z i)) (S z)

def Attains (d : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, AtSize k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (S z) (C z k u)
      (trials m q (fun z ↦ B z+1) W d z) (b u)) ∧ mean b ≤ err z k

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
    let t := trials m q (fun z ↦ B z+1) W d
    |Prune.remainder J hh K e S f A (plans C) X pw t z k - outsideScore J hh K e S f A z k| ≤ t z * err z k + 1 / (2:ℝ)^(z+1) +
      1 / (scale d z : ℝ) := by
  obtain ⟨b,each,le⟩ := ok z k hk
  dsimp only
  unfold Prune.remainder Randomize.avg Joint.averageBalance outsideScore
  rw [mean_switch,mean_subtract]
  refine (mean_abs_le (b := fun u ↦
    (trials m q (fun z ↦ B z+1) W d z : ℝ) * b u + 1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ)) ?_).trans ?_
  · intro u
    have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (src z) (fun i ↦ stage_limit k (J z) u (lim z i))
    refine le_trans (abs_mean (pow_pos (width_pos bits q pw z) _) _ _) ?_
    exact (each u).bound (Y := Joint.records J hh K e f A X z k u)
      (width_pos bits q pw z) (scale_pos d z) eq (z+1)
  · rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const ((J z).nonempty (bits z)),
      mean_const ((J z).nonempty (bits z)),mean_scale]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) le_rfl) le_rfl

theorem Attains.accuracy (ok : Attains J hh K e S f A C d err)
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pwf : PolyBound W)
    (rare : UniformSmall (magnitude err)) :
    Accuracy d (magnitude (fun z k ↦ Prune.remainder J hh K e S f A (plans C) X pw
      (trials m q (fun z ↦ B z+1) W d) z k - outsideScore J hh K e S f A z k)) := by
  have small := rare.mul_poly (trials_poly pm pq (pb.add (PolyBound.const 1)) pwf d)
  refine (((small.add tail).accuracy _).add (inverse d)).mono ?_
  intro z k hk
  rw [magnitude,magnitude,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (ok.bound lim pw src z k hk)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))) le_rfl)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
