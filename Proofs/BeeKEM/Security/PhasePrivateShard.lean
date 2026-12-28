module

public import Proofs.BeeKEM.Security.PhasePrivateSecure
public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnaryMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Learning Learning.BatchFit Learning.BatchFit.Prune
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

open FixedCoins (Algorithms)
open Randomize (avg)

variable {ι : Type*} {r : Nat → Nat} {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Nat → Derived.Actors P bits m q} {X : Drawers P m q h w}
    {U : Algorithms ι bits m q N} {C : Plans bits m q N B W} {d : Nat}

variable {L : Nat → Nat} {R : Shard.Rules bits m q N L W}
    (V : Shard.Meter.Programs R) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (pW : PolyBound W) (ready : Shard.Meter.Ready V)
    (lim : ∀ i z a, Game.QueryBound (A i z a) (q z+1))

include lim

theorem sharded {b : Nat} {err : Nat → Amount}
    (small : UniformSmall (magnitude (avg (count r) err)))
    (ok : ∀ i, Shard.Supported J hh K e S f (A i) R b (err i)) :
    Covered r (Shard.Unary.directory V pm pq pL pW ready) J hh K e S f A := by
  intro d
  refine ⟨b,fun i ↦ Cap.amount q (err i),?_,fun i ↦ ?_⟩
  · exact Cap.rare q small
  · exact (Shard.Unary.normalize (lim i) (ok i)).attains d

theorem shards {b : Nat}
    (ok : ∀ i, Shard.Full J hh K e f (A i) R b) :
    Covered r (Shard.Unary.directory V pm pq pL pW ready) J hh K e S f A := by
  apply Covered.exact
  intro d
  exact ⟨b,fun i ↦ (Shard.Unary.normalize (lim i) (ok i).supported).attains d⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
