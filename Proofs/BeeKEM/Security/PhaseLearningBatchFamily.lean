module

public import Proofs.BeeKEM.Security.PhaseLearningBatchTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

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

abbrev Plans (bits m q N B W : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Plan (m z) (q z) (B z) (W z)

def fit (P : Nat → Suite) (h : Nat → Nat) (C : Plans bits m q N B W)
    (Y : Joint.Records bits m q N w) (pw : ∀ z, 0 < w z) (t : Nat → Nat) (i : Nat) :
    ByKey.Original P bits m q h N B := fun z k d ↦ train k (C z k d) (Y z k d) (pw z) (t z) i

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

def Teachable (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ d, Regular k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (S z) (C z k d) (b d)) ∧ mean b ≤ err z k

def Solved : Prop :=
  ∀ z k, 1 ≤ k → ∀ d,
    Trains k (C z k d) (Joint.scored k (Joint.outputs J hh K e f A z k d))

noncomputable def empirical (t : Nat → Nat) : Amount :=
  fun z k ↦ mean fun d ↦
    penalty k (C z k d) (Joint.records J hh K e f A X z k d) (t z)

noncomputable def loss (pw : ∀ z, 0 < w z) (t : Nat → Nat) : Amount :=
  Randomize.avg (size (widthOf bits q w) t) fun i ↦
    Joint.averageRisk J (ByKey.lift (fit P h C (Joint.records J hh K e f A X)
      (width_pos bits q pw) t i)) hh K e S f A

theorem loss_nonneg (pw : ∀ z, 0 < w z) (t : Nat → Nat) (z k : Nat) :
    0 ≤ loss J hh K e S f A C X pw t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

variable {J hh K e S f A C X} {err : Amount}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (pw : ∀ z, 0 < w z)
    (src : Exact X S)

theorem Solved.teachable (ok : Solved J hh K e f A C) :
    Teachable J hh K e S f A C (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro d
    refine ⟨_,ok z k hk d,?_⟩
    let a := Joint.outputs J hh K e f A z k d
    have nil : {ω | ¬ Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ h (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include lim pw src in
theorem Teachable.empirical_le (ok : Teachable J hh K e S f A C err)
    (t : Nat → Nat) (z k : Nat) (hk : 1 ≤ k) :
    empirical J hh K e f A C X t z k ≤ t z * err z k := by
  obtain ⟨b,stages,hb⟩ := ok z k hk
  refine (Common.Sample.mean_le (g := fun d ↦ (t z : ℝ) * b d) ?_).trans ?_
  · intro d
    have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (src z) (fun u ↦ stage_limit k (J z) d (lim z u))
    exact (stages d).penalty_le (Y := Joint.records J hh K e f A X z k d)
      (width_pos bits q pw z) eq (t z)
  · rw [mean_scale]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

include lim pw src in
theorem bound (d z k : Nat) :
    let l := trials m q B W d
    loss J hh K e S f A C X pw l z k ≤ empirical J hh K e f A C X l z k +
      1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ) := by
  dsimp only
  unfold loss Randomize.avg Joint.averageRisk
  rw [mean_switch]
  refine (Common.Sample.mean_le (g := fun u ↦
    penalty k (C z k u) (Joint.records J hh K e f A X z k u) (trials m q B W d z) +
      1 / (2:ℝ)^(z+1) + 1 / (scale d z : ℝ)) ?_).trans ?_
  · intro u
    have eq := Joint.joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun i ↦ stage (J z) k u (A z i)) (src z) (fun i ↦ stage_limit k (J z) u (lim z i))
    exact fit_risk (C := C z k u) (Y := Joint.records J hh K e f A X z k u)
      (width_pos bits q pw z) (scale_pos d z) eq (z+1)
  · rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const ((J z).nonempty (bits z)),
      mean_const ((J z).nonempty (bits z))]
    exact le_rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
