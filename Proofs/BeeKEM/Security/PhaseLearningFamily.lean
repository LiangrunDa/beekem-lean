module

public import Proofs.BeeKEM.Security.PhaseLearningEligible
public import Proofs.BeeKEM.Security.PhaseRandomMain
public import Proofs.BeeKEM.Security.PhaseByKeyAuditWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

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
variable {m q h N w p t : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Randomize (avg)

abbrev Seeds (bits q N : Nat → Nat) (z : Nat) := Seed (bits z) (N z) (q z+1)

abbrev Basic (P : Nat → Suite) (bits m q h N w : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Pool (P z) (m z) (q z) (h z) (w z)

abbrev Tagged (P : Nat → Suite) (bits m q h N w : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Options (P z) (m z) (q z) (h z) (w z)

def lift (R : Basic P bits m q h N w) : Tagged P bits m q h N w :=
  fun z k d _ ↦ R z k d

def size (w t : Nat → Nat) := fun z ↦ w z ^ t z

theorem size_pos (t : Nat → Nat) (pw : ∀ z, 0 < w z) (z : Nat) : 0 < size w t z :=
  Nat.pow_pos (pw z)

def original (R : Basic P bits m q h N w) (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z) (i : Nat) :
    ByKey.Original P bits m q h N t := fun z k d ↦ bundle (R z k d) (pw z) (pt z) i

def tagged (R : Tagged P bits m q h N w) (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z) (i : Nat) :
    ByKey.Tagged P bits m q h N t := fun z k d ↦ family (R z k d) (pw z) (pt z) i

variable (J : Cuts q N) (R : Tagged P bits m q h N w)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Audit bits q N)
    (pw : ∀ z, 0 < w z) (pt : ∀ z, 0 < t z)

def Fits (p : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ (L : Seeds bits q N z → Nat) (a b : Seeds bits q N z → ℝ),
    (∀ d, Eligible (R z k d) k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (S z) (C z k d) (L d) (a d) (b d)) ∧
    mean (fun d ↦ L d * a d) ≤ p z ∧ mean b ≤ err z k

noncomputable def loss : Amount :=
  avg (size w t) fun i ↦ Audit.averageLoss J (tagged R pw pt i) hh K e S f A C

theorem loss_nonneg (z k : Nat) : 0 ≤ loss J R hh K e S f A C pw pt z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Audit.averageLoss_nonneg J _ hh K e S f A C z k)
    (Nat.cast_nonneg _)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {J R hh K e S f A C} {err : Amount}
include pw pt

theorem Fits.bound (ok : Fits J R hh K e S f A C p err) (z k : Nat) (hk : 1 ≤ k) :
    loss J R hh K e S f A C pw pt z k ≤ err z k + p z / ((t z + 1 : Nat) : ℝ) := by
  obtain ⟨L,a,b,all,g,hb⟩ := ok z k hk
  unfold loss Randomize.avg Audit.averageLoss
  rw [mean_switch]
  refine (Common.Sample.mean_le fun d ↦ (all d).bound (pw z) (pt z)).trans ?_
  rw [Common.Sample.mean_add]
  refine add_le_add hb ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right g (Nat.cast_nonneg _))
  unfold mean
  rw [← Finset.sum_div,div_right_comm]

end Proofs.BeeKEM.Security.Live.Phase.Learning
