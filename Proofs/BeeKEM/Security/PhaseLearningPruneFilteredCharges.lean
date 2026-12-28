module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredExchange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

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

abbrev Attention (P : Nat → Suite) (m q h N : Nat → Nat) :=
  ∀ z, Nat → Fin (N z) → Draw (P z) (m z) (q z) (h z) → Common.Access (m z)

def steps (q : Nat → Nat) : Cuts q (fun z ↦ q z+1) := fun z ↦ Partition.singles (q z)

variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (U : Attention P m q h N)

def Listens : Prop :=
  ∀ z k, StageReads (fun x ↦ A z (Derived.tags x)) (J z) (U z k) k

theorem tiny (z : Nat) : Tiny (steps q z) := by
  intro i
  change i.val + 1 - i.val ≤ 1
  omega

noncomputable def charges (b : Bool) : Amount := fun z k ↦
  mean fun i ↦ value (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun x ↦ A z (Derived.tags x)) (J z) (U z k) k (draws (S z) (m z) (q z) (h z)) i b

def Rare : Prop :=
  ∀ b, UniformSmall (fun z k ↦ ENNReal.ofReal (charges J hh K e S f A U b z k))

noncomputable def balance : Amount := fun z k ↦
  diff (fun b ↦ charges J hh K e S f A U b z k)

theorem charges_nonneg (b : Bool) (z k : Nat) : 0 ≤ charges J hh K e S f A U b z k := by
  unfold charges mean value Measure.real
  positivity

theorem Rare.small (rare : Rare J hh K e S f A U) :
    UniformSmall (magnitude (balance J hh K e S f A U)) := by
  refine ((rare true).add (rare false)).mono fun z k _ ↦ ?_
  unfold magnitude balance diff
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (charges_nonneg J hh K e S f A U true z k),
        abs_of_nonneg (charges_nonneg J hh K e S f A U false z k)])

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem outsideScore_eq (short : ∀ z, Tiny (J z)) (reads : Listens J A U) :
    outsideScore J hh K e S f A = balance J hh K e S f A U := by
  funext z k
  unfold balance charges
  rw [diff_mean (fun i ↦ value (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun x ↦ A z (Derived.tags x)) (J z) (U z k) k (draws (S z) (m z) (q z) (h z)) i)]
  exact exchange _ _ _ _ _ _ _ (short z) (reads z k)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
