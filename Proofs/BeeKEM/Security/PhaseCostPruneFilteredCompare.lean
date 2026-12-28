module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredAdequate
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryCriterion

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

open FixedCoins (Algorithms exactEnd)

variable {ι : Type*} (U : Algorithms ι bits m q N)

variable {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {X : Drawers P m q h w} {U}

theorem compare {a b : Amount}
    (ok : ∀ d : Nat, ∃ c : Amount, Accuracy d (magnitude (fun z k ↦ c z k - b z k)) ∧
      Residual.Close a c) : Residual.Close a b := by
  apply UniformSmall.by_approximation
  intro d
  obtain ⟨c,rate,close⟩ := ok d
  refine ⟨_,_,rate,close,fun z k _ ↦ ?_⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_comm]
  exact abs_sub_le _ (c z k) _

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Adequate.close (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (pw : ∀ z, 0 < w z) (src : Exact X S) {a : Amount}
    (ok : Adequate U J hh K e S f A)
    (primitives : ∀ i d, Residual.Close a
      (Prune.remainder J hh K e S f A (plans (U i d).plan) X pw
        (trials m q (fun z ↦ (U i d).groups z+1) (U i d).width d))) :
    Residual.Close a (outsideScore J hh K e S f A) := by
  apply compare
  intro d
  obtain ⟨i,err,small,good⟩ := ok d
  exact ⟨_,good.accuracy lim pw src pm pq (U i d).few (U i d).small small,primitives i d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
