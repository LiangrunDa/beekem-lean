module

public import Proofs.BeeKEM.Security.CommonSampleMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery.Retry (mean)
open AllowedTargets

variable {P : Suite} {n m q h k L d M u a r w : Nat}

abbrev Menus (m q u L : Nat) := Fin u → Menu m q L

variable (J : Menus m q u L) (k : Nat) (use : Access m)
    (p : Residual.Rule m) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

noncomputable def residual : ℝ :=
  mean fun s ↦ Residual.gap (q := q) ((J s).chosen k use) hh K e f S A k

noncomputable def rejected (b : Bool) : ℝ :=
  mean fun s ↦ Residual.missed (q := q) ((J s).chosen k use) hh K e f S A k b

noncomputable def monitored : ℝ :=
  mean fun s ↦ diff (Mass.coverage ((J s).design k use) p hh K e f S A)

noncomputable def missed (b : Bool) : ℝ :=
  mean fun s ↦ Mass.miss ((J s).chosen k use) p (generate m q h hh K e) f
    (fun x ↦ A (Derived.tags x)) k (draws S m q h) b

noncomputable def drift : ℝ :=
  diff (Mass.active p (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h))

noncomputable def risk : ℝ :=
  missed J k use p hh K e f S A false + max 0 (drift k p hh K e f S A)

theorem risk_all :
    risk J k use (Mass.any m) hh K e f S A = missed J k use (Mass.any m) hh K e f S A false := by
  have eq : drift k (Mass.any m) hh K e f S A = 0 := by
    simp [drift, diff, Mass.active, Mass.event, Mass.any]
  rw [risk, eq, max_self, add_zero]

theorem risk_nonneg : 0 ≤ risk J k use p hh K e f S A :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    (Nat.cast_nonneg _)) (le_max_left ..)

theorem rejected_nonneg (b : Bool) : 0 ≤ rejected J k use hh K e f S A b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

theorem difference : residual J k use hh K e f S A = diff (rejected J k use hh K e f S A) :=
  Lottery.Retry.mean_diff fun s ↦ Residual.missed (q := q) ((J s).chosen k use) hh K e f S A k

theorem rejected_le (permit : Mass.Admits p k) (b : Bool) :
    rejected J k use hh K e f S A b ≤ missed J k use p hh K e f S A b :=
  mean_le fun _ ↦ Mass.rate_le _ _ _ _ _ _ _ permit _

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem balance (hu : 0 < u) :
    monitored J k use p hh K e f S A + diff (missed J k use p hh K e f S A) =
      drift k p hh K e f S A := by
  simp only [monitored, drift, diff, missed, Mass.coverage, Menu.design, mean]
  rw [← sub_div, ← Finset.sum_sub_distrib, ← add_div, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Lottery.Retry.mean_const hu _)
  unfold mean
  refine congrArg (· / (u : ℝ)) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [← Mass.partition ((J s).chosen k use) p _ _ _ _ _ true,
      ← Mass.partition ((J s).chosen k use) p _ _ _ _ _ false]
  ring

theorem interval (hu : 0 < u) (permit : Mass.Admits p k) :
    let y := rejected J k use hh K e f S A false
    let x := residual J k use hh K e f S A
    (-y) ≤ x ∧ x ≤ missed J k use p hh K e f S A false - y +
      drift k p hh K e f S A - monitored J k use p hh K e f S A := by
  intro y x
  dsimp only [x,y]
  rw [difference, diff]
  have h := balance J k use p hh K e f S A hu
  unfold diff at h
  constructor
  · linarith only [rejected_nonneg J k use hh K e f S A true]
  · linarith only [h, rejected_le J k use p hh K e f S A permit true]

theorem transfer (hu : 0 < u) (permit : Mass.Admits p k) :
    |residual J k use hh K e f S A| ≤
      risk J k use p hh K e f S A + |monitored J k use p hh K e f S A| := by
  have bounds := interval J k use p hh K e f S A hu permit
  dsimp only at bounds
  rw [abs_le, risk]
  constructor
  · linarith only [bounds.1, rejected_le J k use p hh K e f S A permit false,
      le_max_left (0 : ℝ) (drift k p hh K e f S A), abs_nonneg (monitored J k use p hh K e f S A)]
  · linarith only [bounds.2, rejected_nonneg J k use hh K e f S A false,
      le_max_right (0 : ℝ) (drift k p hh K e f S A), neg_le_abs (monitored J k use p hh K e f S A)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Sample
