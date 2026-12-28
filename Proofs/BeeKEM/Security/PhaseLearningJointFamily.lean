module

public import Proofs.BeeKEM.Security.PhaseLearningJointLaw
public import Proofs.BeeKEM.Security.PhaseLearningJointRisk
public import Proofs.BeeKEM.Security.PhaseLearningJointReduction
public import Proofs.BeeKEM.Security.PhaseLearningTeachPairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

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

open Teach (Plans)

abbrev Records (bits m q N w : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Fin (w z) → Pair (m z)

def records (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (X : Drawers P m q h w) :
    Records bits m q N (widthOf bits q w) :=
  fun z k d i ↦ run k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k d (A z t)) (sample (Q := q z+1) (X z) i)

def fit (P : Nat → Suite) (h : Nat → Nat) (C : Plans bits m q N B W)
    (Y : Records bits m q N w) (pw : ∀ z, 0 < w z) (t : Nat → Nat) (i : Nat) :
    ByKey.Original P bits m q h N B := fun z k d ↦ train k (C z k d) (Y z k d) (pw z) (t z) i

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Plans bits m q N B W)
    (X : Drawers P m q h w)

def Supported (p : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ (a b : Seeds bits q N z → ℝ),
    (∀ d, Regular k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (S z) (C z k d) (a d) (b d)) ∧
    mean a ≤ p z ∧ mean b ≤ err z k

noncomputable def loss (pw : ∀ z, 0 < w z) (t : Nat → Nat) : Amount :=
  Randomize.avg (size (widthOf bits q w) t) fun i ↦
    averageRisk J (ByKey.lift (fit P h C (records J hh K e f A X)
      (width_pos bits q pw) t i)) hh K e S f A

theorem loss_nonneg (pw : ∀ z, 0 < w z) (t : Nat → Nat) (z k : Nat) :
    0 ≤ loss J hh K e S f A C X pw t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {J hh K e S f A C X} {err : Amount}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (pw : ∀ z, 0 < w z)
    (src : Exact X S)

include lim pw src

theorem Supported.bound (ok : Supported J hh K e S f A C p err)
    (t : Nat → Nat) (z k : Nat) (hk : 1 ≤ k) :
    loss J hh K e S f A C X pw t z k ≤
      ((t z + 1 : Nat) : ℝ) * err z k + p z / ((t z + 1 : Nat) : ℝ) := by
  obtain ⟨a,b,stages,g,hb⟩ := ok z k hk
  unfold loss Randomize.avg averageRisk
  rw [mean_switch]
  refine (Common.Sample.mean_le (g := fun d ↦ ((t z + 1 : Nat) : ℝ) * b d +
    a d / ((t z + 1 : Nat) : ℝ)) ?_).trans ?_
  · intro d
    have eq := joint_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (src z) (fun u ↦ stage_limit k (J z) d (lim z u))
    exact (stages d).bound (Y := records J hh K e f A X z k d) (width_pos bits q pw z) eq (t z)
  · rw [Common.Sample.mean_add,mean_scale]
    refine add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right g (Nat.cast_nonneg _))
    unfold mean
    rw [← Finset.sum_div, div_right_comm]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
