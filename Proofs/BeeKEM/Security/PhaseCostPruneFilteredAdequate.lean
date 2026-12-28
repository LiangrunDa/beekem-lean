module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredScope
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFamily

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

def Adequate (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) : Prop :=
  ∀ d, ∃ i err, UniformSmall (magnitude err) ∧
    Attains J hh K e S f A (U i d).plan d err

variable {J : Cuts q N} {F : Fields bits m q N W}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

theorem Bounded.adequate (V : Programs F) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Greedy.Meter.Ready V)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (ok : Bounded J hh K e S f A F) :
    Adequate (exactEnd (Cap.programs V) pm pq pW (Cap.ready V ready)) J hh K e S f A := by
  obtain ⟨r,err,small,good⟩ := ok
  exact fun d ↦ ⟨r,_,Cap.rare q small,good.attains lim d⟩

theorem bounded_of_all (ok : FixedCoins.Bounded J hh K e S f A F) :
    Bounded J hh K e S f A F := by
  obtain ⟨r,err,small,good⟩ := ok
  exact ⟨r,err,small,of_supported good⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered
