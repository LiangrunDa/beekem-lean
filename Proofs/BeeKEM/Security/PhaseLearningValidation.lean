module

public import Proofs.BeeKEM.Security.PhaseLearningCriterion
public import Proofs.BeeKEM.Security.PhaseLearningTrials

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut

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
variable {m q h N w p t B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open ByKey (Audit)
open Residual (Amount magnitude)
open Lottery.AddressSampler (finite)

abbrev Method (bits m q N t : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → (Fin (t z) → Trace (m z)) → Trace (m z) → Prop

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (C : Audit bits q N)
    (F : Method bits m q N t) (X : Drawers P m q h w)
    (U : Nat → ByKey.Tagged P bits m q h N B)

def Certified (p : Nat → Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ (a b : Seeds bits q N z → ℝ),
    (∀ d, Criterion k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (S z) (C z k d) (F z k d) (a d) (b d)) ∧
    mean a ≤ p z ∧ mean b ≤ err z k

def Realizes : Prop :=
  ∀ z k, 1 ≤ k → ∀ d,
    Implements k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (F z k d) (records J hh K e f A X z k d)
      (fun i ↦ Pack.Keyed.Policy.profile (U i z k d))

noncomputable def loss (w t : Nat → Nat) : Amount :=
  Randomize.avg (size (widthOf bits q w) t) fun i ↦
    Audit.averageLoss J (U i) hh K e S f A C

theorem loss_nonneg (w t : Nat → Nat) (z k : Nat) :
    0 ≤ loss J hh K e S f A C U w t z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Audit.averageLoss_nonneg J _ hh K e S f A C z k)
    (Nat.cast_nonneg _)

def Exact (X : Drawers P m q h w) (S : ∀ z, Sources (P z) Unit) : Prop :=
  ∀ z, MeasurePreserving (X z) (finite (Fin (w z))) (draws (S z) (m z) (q z) (h z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {J hh K e S f A C F X U} {err : Amount}
variable (lim : ∀ z u, Game.QueryBound (A z u) (q z+1)) (pw : ∀ z, 0 < w z)
    (src : Exact X S)

include lim pw src

theorem Certified.bound (ok : Certified J hh K e S f A C F p err)
    (real : Realizes J hh K e f A F X U) (z k : Nat) (hk : 1 ≤ k) :
    loss J hh K e S f A C U w t z k ≤ err z k + p z / ((t z + 1 : Nat) : ℝ) := by
  obtain ⟨a,b,all,g,hb⟩ := ok z k hk
  unfold loss Randomize.avg Audit.averageLoss
  rw [mean_switch]
  refine (Common.Sample.mean_le (g := fun d ↦ b d + a d / ((t z + 1 : Nat) : ℝ)) ?_).trans ?_
  · intro d
    have eq := record_law k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (A z u)) (src z) (fun u ↦ stage_limit k (J z) d (lim z u))
    have le := (all d).bound (Y := records J hh K e f A X z k d)
      (V := fun i ↦ Pack.Keyed.Policy.profile (U i z k d))
      (width_pos bits q pw z) eq (real z k hk d)
    exact le
  · rw [Common.Sample.mean_add]
    refine add_le_add hb ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right g (Nat.cast_nonneg _))
    unfold mean
    rw [← Finset.sum_div, div_right_comm]

end Proofs.BeeKEM.Security.Live.Phase.Learning.HeldOut
