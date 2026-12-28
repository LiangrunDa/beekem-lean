module

public import Proofs.BeeKEM.Security.PhaseCollect
public import Proofs.BeeKEM.Security.CommonRouteCensusRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

open Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Lottery.Retry (mean)
open Batch.Path

structure Bounds (score tests probe error missed : ℝ) : Prop where
  small : |score - tests| ≤ error
  lower : tests - score ≤ missed
  upper : score - tests + probe ≤ missed

namespace Bounds

variable {a d c r m : ℝ}

theorem reduced (h : Bounds a d c r m) : |a| ≤ r + |d| :=
  calc
    |a| = |(a-d)+d| := by rw [sub_add_cancel]
    _ ≤ |a-d| + |d| := abs_add_le _ _
    _ ≤ r + |d| := add_le_add h.small le_rfl

theorem covered (h : Bounds a d c r m) : |a| ≤ m + (|d| + |c|) := by
  rw [abs_le]
  constructor
  · linarith only [h.lower, neg_le_abs d, abs_nonneg c]
  · linarith only [h.upper, le_abs_self d, neg_le_abs c]

theorem average {u : Nat} {a d c r m : Fin u → ℝ}
    (each : ∀ i, Bounds (a i) (d i) (c i) (r i) (m i)) :
    Bounds (mean a) (mean d) (mean c) (mean r) (mean m) := by
  have sub (f g : Fin u → ℝ) : mean f - mean g = mean fun i ↦ f i - g i := by
    simp only [mean, Finset.sum_sub_distrib,sub_div]
  constructor
  · rw [abs_sub_le_iff,sub,sub]
    exact ⟨Common.Sample.mean_le fun i ↦ (abs_sub_le_iff.mp (each i).small).1,
      Common.Sample.mean_le fun i ↦ (abs_sub_le_iff.mp (each i).small).2⟩
  · rw [sub]
    exact Common.Sample.mean_le fun i ↦ (each i).lower
  · rw [sub, ← Common.Sample.mean_add]
    exact Common.Sample.mean_le fun i ↦ (each i).upper

end Bounds

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {X : Type} {m q h L M : Nat}
    (R : Route.Branch P m q h X) (J : X → Design m q k L M)
    (p : Residual.Rule m) (D : Data (Wide.User m) (Wide.Draw P m q h) P n)
    (f : Transform (Wide.Draw P m q h) n)
    (A : Wide.Derived.Tagged P n m q) (S : Sources P Unit)

theorem directional (permit : Mass.Admits p k) :
    -diff (Route.missed R J D f A S) ≤ Census.penalty R J p D f A S ∧
    diff (Route.missed R J D f A S) + diff (Census.hit R J p D f A S) ≤
      Census.penalty R J p D f A S := by
  have lo (b : Bool) : 0 ≤ Route.missed R J D f A S b := measureReal_nonneg
  have hd := le_max_right (0 : ℝ)
    (diff (Mass.active p D f (fun x ↦ A (Wide.Derived.tags x)) k (Wide.draws S m q h)))
  have low := le_max_left (0 : ℝ)
    (diff (Mass.active p D f (fun x ↦ A (Wide.Derived.tags x)) k (Wide.draws S m q h)))
  unfold Census.penalty
  unfold diff at *
  constructor
  · linarith only [lo true,low,Census.rate_le R J p D f A S permit false]
  · linarith only [lo false,hd,Census.rate_le R J p D f A S permit true,
      Census.partition R J p D f A S true, Census.partition R J p D f A S false]

end Proofs.BeeKEM.Security.Live.Phase
